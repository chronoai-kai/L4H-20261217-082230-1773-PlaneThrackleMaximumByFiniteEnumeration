import Mathlib.Data.List.Permutation

namespace ReducedFourVertex

abbrev Edge := Nat × Nat
abbrev Rotation := List (Nat × Nat)

def endpointPairs : List Edge := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

def disjoint (a b : Edge) : Bool :=
  a.1 != b.1 && a.1 != b.2 && a.2 != b.1 && a.2 != b.2

/-- A path between endpoints gets one interior label if its complementary
edge is present. Each complementary pair shares a unique label. -/
def paths (edges : List Edge) : List (List Nat) :=
  edges.zipIdx.map fun (edge, i) =>
    match edges.zipIdx.find? (fun (other, _) => disjoint edge other) with
    | none => [edge.1, edge.2]
    | some (_, j) => [edge.1, 4 + 6 * min i j + max i j, edge.2]

structure Dart where
  vertex : Nat
  edge : Nat
  deriving Inhabited

def darts (edges : List Edge) : Array Dart :=
  ((paths edges).zipIdx.flatMap fun (path, edge) =>
    (path.zip path.tail).flatMap fun (u, v) => [⟨u, edge⟩, ⟨v, edge⟩]).toArray

def vertexCycles (ds : Array Dart) (vertex : Nat) : List Rotation :=
  let incident := (List.range ds.size).filter fun i => ds[i]!.vertex == vertex
  match incident with
  | [] => []
  | first :: rest =>
    rest.permutations'.filterMap fun permutation =>
      let successors := (first :: permutation).zip (permutation ++ [first])
      if vertex < 4 || successors.all fun (i, j) => ds[i]!.edge != ds[j]!.edge then
        some successors
      else
        none

def rotations (ds : Array Dart) (vertices : List Nat) : List Rotation :=
  vertices.foldr (fun v systems =>
    (vertexCycles ds v).flatMap fun cycle => systems.map (cycle ++ ·)) [[]]

def reverseDart (n : Nat) : Nat :=
  if n % 2 == 0 then n + 1 else n - 1

def nextFace (rotation : Array Nat) (n : Nat) : Nat :=
  rotation[reverseDart n]!

def markFace (next : Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, _, visited => visited
  | fuel + 1, dart, visited =>
    if visited.testBit dart then visited
    else markFace next fuel (next dart) (visited ||| (1 <<< dart))

def faceCount (ds : Array Dart) (r : Rotation) : Nat :=
  let rotation := r.foldl (fun table (i, j) => table.set! i j) (Array.replicate ds.size 0)
  ((List.range ds.size).foldl (fun (visited, faces) dart =>
    if visited.testBit dart then (visited, faces)
    else (markFace (nextFace rotation) ds.size dart visited, faces + 1)) (0, 0)).2

def rotationCounts (m : Nat) : Nat × Nat :=
  let graphs := endpointPairs.sublists.filter (fun edges => edges.length == m)
  graphs.foldl (fun (tested, accepted) edges =>
    let ds := darts edges
    let vertices := (ds.toList.map Dart.vertex).eraseDups
    let systems := rotations ds vertices
    let planar := systems.filter fun r => vertices.length + faceCount ds r == ds.size / 2 + 2
    (tested + systems.length, accepted + planar.length)) (0, 0)

theorem four_edge_reduced_rotation_count : rotationCounts 4 = (60, 24) := by
  cbv

set_option cbv.maxSteps 500000 in
theorem five_edge_reduced_rotation_count : rotationCounts 5 = (96, 0) := by
  cbv

set_option cbv.maxSteps 500000 in
theorem six_edge_reduced_rotation_count : rotationCounts 6 = (128, 0) := by
  cbv

end ReducedFourVertex

#print axioms ReducedFourVertex.four_edge_reduced_rotation_count
#print axioms ReducedFourVertex.five_edge_reduced_rotation_count
#print axioms ReducedFourVertex.six_edge_reduced_rotation_count
