-- SPDX-License-Identifier: CC-BY-4.0
import Target
import Mathlib

namespace BoundaryOrbit

variable {D : Type*}

def follows (f : D → D) : D → List D → D → Prop
  | x, [], y => x = y
  | x, v :: vs, y => x = v ∧ follows f (f v) vs y

/-- The bounded iterates of an open walk record exactly its listed vertices. -/
private theorem listed_iff {f : D → D} {start finish vertex : D} {walk : List D}
    (trace : follows f start walk finish) :
    vertex ∈ walk ↔ ∃ k < walk.length, (f^[k]) start = vertex := by
  induction walk generalizing start with
  | nil => simp
  | cons head tail ih =>
    rcases trace with ⟨rfl, trace⟩
    constructor
    · intro member
      rcases List.mem_cons.mp member with atHead | rest
      · exact ⟨0, by simp, atHead.symm⟩
      · obtain ⟨k, bound, step⟩ := (ih trace).mp rest
        exact ⟨k + 1, by simpa using Nat.succ_lt_succ bound,
           (Function.iterate_succ_apply f k _).trans step⟩
    · rintro ⟨k, bound, step⟩
      cases k with
      | zero => exact List.mem_cons.mpr (Or.inl step.symm)
      | succ k =>
        rw [Function.iterate_succ_apply] at step
        exact List.mem_cons.mpr (Or.inr ((ih trace).mpr ⟨k, by simpa using bound, step⟩))

private theorem iterate_end {f : D → D} {start finish : D} {walk : List D}
    (trace : follows f start walk finish) : (f^[walk.length]) start = finish := by
  induction walk generalizing start with
  | nil => exact trace
  | cons head tail ih =>
    rcases trace with ⟨rfl, trace⟩
    rw [List.length_cons, Function.iterate_succ_apply]
    exact ih trace

private theorem iterate_mem {f : D → D} {start : D} {walk : List D}
    (trace : follows f start walk start) (nonempty : walk ≠ []) (k : ℕ) :
    (f^[k]) start ∈ walk := by
  have positive : 0 < walk.length := by cases walk <;> simp_all
  have current : start ∈ walk := (listed_iff trace).mpr ⟨0, positive, rfl⟩
  induction k with
  | zero => exact current
  | succ k ih =>
    obtain ⟨j, bound, eq⟩ := (listed_iff trace).mp ih
    have replacement : (f^[k + 1]) start = (f^[j + 1]) start := by
      simp only [Function.iterate_succ_apply']
      rw [eq]
    rw [replacement]
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt bound) with within | atEnd
    · exact (listed_iff trace).mpr ⟨j + 1, within, rfl⟩
    · change j + 1 = walk.length at atEnd
      rw [atEnd, iterate_end trace]
      exact current

/-- A closed nonempty list gives the exact finite orbit once the cutoff
covers one traversal. This also covers one-dart boundary cycles. -/
theorem bounded_orbit_eq_list [DecidableEq D] {f : D → D} {start : D} (walk : List D)
    (nonempty : walk ≠ []) (closed : follows f start walk start) {cutoff : ℕ}
    (longEnough : walk.length ≤ cutoff) :
    (Finset.range cutoff).image (fun k => (f^[k]) start) = walk.toFinset := by
  ext vertex
  simp only [Finset.mem_image, Finset.mem_range, List.mem_toFinset]
  constructor
  · rintro ⟨k, _, rfl⟩
    exact iterate_mem closed nonempty k
  · intro listed
    obtain ⟨k, bound, value⟩ := (listed_iff closed).mp listed
    exact ⟨k, bound.trans_le longEnough, value⟩

/-- Any closed boundary walk with distinct darts fits within the frozen
cutoff, so its face orbit is exactly its dart list. -/
theorem frozen_orbit_eq_list {m : ℕ} {f : Dart30 m → Dart30 m} {start : Dart30 m}
    (walk : List (Dart30 m)) (nonempty : walk ≠ []) (distinct : walk.Nodup)
    (closed : follows f start walk start) :
    orbit30 f start = walk.toFinset := by
  apply bounded_orbit_eq_list walk nonempty closed
  have lengthBound : walk.length ≤ Fintype.card (Dart30 m) := distinct.length_le_card
  have cardDarts : Fintype.card (Dart30 m) = 2 * m * (m + 1) := by
    simp [Dart30, Fintype.card_prod]
    ring
  rw [cardDarts] at lengthBound
  omega

end BoundaryOrbit

#print axioms BoundaryOrbit.bounded_orbit_eq_list
#print axioms BoundaryOrbit.frozen_orbit_eq_list
