import ThreeVertexEnumeration

private def fourPaths : Path30 4 4 := ![![0, 5, 6, 7, 8, 1], ![0, 9, 10, 11, 12, 2], ![0, 4, 13, 14, 15, 3], ![1, 4, 16, 17, 18, 2]]

private def rotationRows : Fin 4 → Fin 10 → Dart30 4 := ![
  ![(2, 0, false), (0, 1, false), (0, 0, true), (0, 2, false), (0, 1, true), (0, 3, false), (0, 2, true), (0, 4, false), (0, 3, true), (3, 0, false)],
  ![(0, 0, false), (1, 1, false), (1, 0, true), (1, 2, false), (1, 1, true), (1, 3, false), (1, 2, true), (1, 4, false), (1, 3, true), (3, 4, true)],
  ![(1, 0, false), (3, 0, true), (3, 1, false), (2, 2, false), (2, 1, true), (2, 3, false), (2, 2, true), (2, 4, false), (2, 3, true), (2, 4, true)],
  ![(0, 4, true), (2, 1, false), (2, 0, true), (3, 2, false), (3, 1, true), (3, 3, false), (3, 2, true), (3, 4, false), (3, 3, true), (1, 4, true)]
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
