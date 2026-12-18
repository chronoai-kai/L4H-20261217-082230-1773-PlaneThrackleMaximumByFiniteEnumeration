import Target
import Mathlib

private def trianglePath : Path30 3 3 :=
  ![![0, 3, 4, 5, 1], ![0, 6, 7, 8, 2], ![1, 9, 10, 11, 2]]

private def triangleRotation (d : Dart30 3) : Dart30 3 :=
  let (edge, step, back) := d
  if back then
    if step ≠ 3 then (edge, step + 1, false)
    else if edge = 0 then (2, 0, false)
    else if edge = 1 then (2, 3, true)
    else (1, 3, true)
  else
    if step ≠ 0 then (edge, step - 1, true)
    else if edge = 0 then (1, 0, false)
    else if edge = 1 then (0, 0, false)
    else (0, 3, true)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem accepts_triangle_on_three_vertices : accepts30 3 3 = true := by
  simp only [accepts30, Bool.or_eq_true, decide_eq_true_eq]
  exact Or.inr ⟨trianglePath, triangleRotation, by decide +kernel⟩

theorem accepted_cardinality_bound {n m : ℕ} (h : accepts30 n m = true) :
    m ≤ Fintype.card {ab : Fin n × Fin n // ab.1 < ab.2} := by
  simp only [accepts30, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with rfl | ⟨w, r, checked⟩
  · exact Nat.zero_le _
  simp only [valid30, Bool.and_eq_true, decide_eq_true_eq] at checked
  have endpoints := checked.1.1.1.1.1.1.1.2
  have oriented := checked.1.1.1.1.1.1.2
  have meetsOnce := checked.1.1.1.1.1.2
  let a (i : Fin m) : Fin n := ⟨(w i 0).val, (endpoints i 0).mpr (Or.inl rfl)⟩
  let b (i : Fin m) : Fin n :=
    ⟨(w i (Fin.last (m+1))).val, (endpoints i _).mpr (Or.inr rfl)⟩
  let edge (i : Fin m) : {ab : Fin n × Fin n // ab.1 < ab.2} :=
    ⟨(a i, b i), oriented i⟩
  have injective : Function.Injective edge := by
    intro i j same
    by_contra different
    have start : w i 0 = w j 0 := Fin.ext (congrArg (fun x => x.val.1.val) same)
    have finish : w i (Fin.last (m+1)) = w j (Fin.last (m+1)) :=
      Fin.ext (congrArg (fun x => x.val.2.val) same)
    let common := Finset.univ.image (w i) ∩ Finset.univ.image (w j)
    have startMem : w i 0 ∈ common := Finset.mem_inter.mpr
      ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩,
        Finset.mem_image.mpr ⟨0, Finset.mem_univ _, start.symm⟩⟩
    have finishMem : w i (Fin.last (m+1)) ∈ common := Finset.mem_inter.mpr
      ⟨Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩,
        Finset.mem_image.mpr ⟨_, Finset.mem_univ _, finish.symm⟩⟩
    have atLeastTwo : 1 < common.card :=
      Finset.one_lt_card.mpr ⟨_, startMem, _, finishMem, ne_of_lt (oriented i)⟩
    exact (ne_of_gt atLeastTwo) (meetsOnce i j different)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective edge injective

theorem enumeration_answer_three : answer30 3 = 3 := by
  apply le_antisymm
  · apply Finset.sup_le
    intro m hm
    have bound := accepted_cardinality_bound ((Finset.mem_filter.mp hm).2)
    rwa [show Fintype.card {ab : Fin 3 × Fin 3 // ab.1 < ab.2} = 3 by decide] at bound
  · apply Finset.le_sup (f := id)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by decide), accepts_triangle_on_three_vertices⟩

#print axioms accepts_triangle_on_three_vertices
#print axioms accepted_cardinality_bound
#print axioms enumeration_answer_three
