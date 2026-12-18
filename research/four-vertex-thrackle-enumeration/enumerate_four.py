from collections import defaultdict
from itertools import combinations, permutations, product
from time import monotonic


def label_paths(edges):
    size = len(edges)
    next_label = 4
    crossings = {}
    for left, right in combinations(range(size), 2):
        if set(edges[left]).isdisjoint(edges[right]):
            crossings[left] = crossings[right] = next_label
            next_label += 1
    paths = []
    for i, (first, last) in enumerate(edges):
        interior = [crossings[i]] if i in crossings else []
        fillers = size - len(interior)
        paths.append([first, *interior, *range(next_label, next_label + fillers), last])
        next_label += fillers
    assert next_label <= 4 + size * size
    return paths


def rotations(paths):
    at_vertex = defaultdict(list)
    for edge, path in enumerate(paths):
        for step, (u, v) in enumerate(zip(path, path[1:])):
            at_vertex[u].append((edge, step, False))
            at_vertex[v].append((edge, step, True))
    choices = []
    for vertex, darts in at_vertex.items():
        first, *rest = darts
        options = []
        for tail in permutations(rest):
            cycle = (first, *tail)
            following = cycle[1:] + cycle[:1]
            if vertex >= 4 and len(cycle) == 4:
                if any(a[0] == b[0] for a, b in zip(cycle, following)):
                    continue
            options.append(dict(zip(cycle, following)))
        choices.append(options)
    for systems in product(*choices):
        yield {dart: successor for system in systems for dart, successor in system.items()}


def cycles(permutation):
    remaining = set(permutation)
    result = 0
    while remaining:
        at = next(iter(remaining))
        while at in remaining:
            remaining.remove(at)
            at = permutation[at]
        result += 1
    return result


def check_rotation(paths, rotation):
    darts = set(rotation)
    reverse = {(edge, slot, back): (edge, slot, not back) for edge, slot, back in darts}
    face = {dart: rotation[reverse[dart]] for dart in darts}
    vertices = len(set().union(*map(set, paths)))
    edges = sum(len(path) - 1 for path in paths)
    return vertices + cycles(face) == edges + 2


def emit_lean(paths, rotation):
    labels = ", ".join("![" + ", ".join(map(str, path)) + "]" for path in paths)
    rows = []
    for i in range(4):
        entries = []
        for j in range(5):
            for back in (False, True):
                ii, jj, bb = rotation[i, j, back]
                entries.append(f"({ii}, {jj}, {str(bb).lower()})")
        rows.append("  ![" + ", ".join(entries) + "]")
    rows = ",\n".join(rows)
    with open("FourVertexCertificate.lean", "w") as lean:
        lean.write(f"""import ThreeVertexEnumeration

private def fourPaths : Path30 4 4 := ![{labels}]

private def rotationRows : Fin 4 → Fin 10 → Dart30 4 := ![
{rows}
]

private def fourRotation (d : Dart30 4) : Dart30 4 :=
  rotationRows d.1 ⟨2 * d.2.1.val + d.2.2.toNat, by
    have hb : d.2.2.toNat ≤ 1 := by cases d.2.2 <;> decide
    omega⟩

theorem four_vertex_rotation_certificate : valid30 fourPaths fourRotation = true := by
  decide +kernel

theorem four_le_enumeration_answer : 4 ≤ answer30 4 := by
  apply Finset.le_sup (f := id)
  apply Finset.mem_filter.mpr
  refine ⟨by decide, ?_⟩
  simp only [accepts30, Bool.or_eq_true, decide_eq_true_eq]
  exact Or.inr ⟨fourPaths, fourRotation, four_vertex_rotation_certificate⟩

#print axioms four_vertex_rotation_certificate
#print axioms four_le_enumeration_answer
""")


if __name__ == "__main__":
    start = monotonic()
    try:
        potential = list(combinations(range(4), 2))
        selected = ((0, 1), (0, 2), (0, 3), (1, 2))
        for size in range(1, 7):
            graph_count = 0
            tested = 0
            accepted = 0
            accepted_graphs = 0
            for edges in combinations(potential, size):
                graph_count += 1
                paths = label_paths(edges)
                found = False
                for rotation in rotations(paths):
                    tested += 1
                    if check_rotation(paths, rotation):
                        accepted += 1
                        found = True
                        if edges == selected:
                            emit_lean(paths, rotation)
                accepted_graphs += found
            print(f"edges={size} graphs={graph_count} rotations={tested} "
                  f"accepted={accepted} graphs_accepted={accepted_graphs}")
        print("reason=all nonempty simple endpoint graphs and reduced rotations enumerated")
    finally:
        print(f"elapsed_seconds={monotonic() - start:.3f}")
