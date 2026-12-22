import Mathlib

namespace ThrackleFanBoundary

/-- The reduced fan has one spoke per station and one vertical edge between
consecutive stations. Each constructor records a directed traversal. -/
inductive Dart where
  | out (station : ℕ)
  | back (station : ℕ)
  | up (segment : ℕ)
  | down (segment : ℕ)
  deriving DecidableEq

/-- Stations run from zero to `last`. Segments run from zero to `last - 1`. -/
def Valid (last : ℕ) : Dart → Prop
  | .out i | .back i => i ≤ last
  | .up i | .down i => i < last

/-- Apply edge reversal and then the rotation at the new tail. -/
def faceNext (last : ℕ) : Dart → Dart
  | .out 0 => .up 0
  | .out (i + 1) => .down i
  | .back i => .out (if i < last then i + 1 else 0)
  | .up i => if i + 1 < last then .up (i + 1) else .back last
  | .down i => .back i

/-- The outer face has no index. Each triangular face has its vertical segment index. -/
def faceCode (last : ℕ) : Dart → Option ℕ
  | .out 0 => none
  | .out (i + 1) => some i
  | .back i => if i < last then some i else none
  | .up _ => none
  | .down i => some i

theorem valid_next {last : ℕ} (positive : 0 < last) {d : Dart} (valid : Valid last d) :
    Valid last (faceNext last d) := by
  cases d with
  | out i => cases i <;> simp_all [Valid, faceNext]
  | back i =>
    by_cases h : i < last
    · simp [faceNext, Valid, h, Nat.succ_le_of_lt h]
    · simp [faceNext, Valid, h]
  | up i => by_cases h : i + 1 < last <;> simp [faceNext, Valid, h]
  | down i =>
    simp [Valid, faceNext] at valid ⊢
    omega

theorem code_next {last : ℕ} {d : Dart} (valid : Valid last d) :
    faceCode last (faceNext last d) = faceCode last d := by
  cases d with
  | out i => cases i <;> rfl
  | back i => by_cases h : i < last <;> simp [faceNext, faceCode, h]
  | up i => by_cases h : i + 1 < last <;> simp [faceNext, faceCode, h]
  | down i => simp [faceNext, faceCode, Valid] at *; exact valid

theorem code_iterate {last : ℕ} (positive : 0 < last) {d : Dart} (valid : Valid last d)
    (steps : ℕ) : faceCode last ((faceNext last)^[steps] d) = faceCode last d := by
  induction steps generalizing d with
  | zero => rfl
  | succ steps ih =>
    rw [Function.iterate_succ_apply,
      ih (valid_next positive valid), code_next valid]

theorem outer_up {last : ℕ} {i : ℕ} (valid : i < last) :
    (faceNext last)^[i + 1] (.out 0) = .up i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    simp [faceNext, valid]

theorem outer_back {last : ℕ} (positive : 0 < last) :
    (faceNext last)^[last + 1] (.out 0) = .back last := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : last ≠ 0)
  rw [Function.iterate_succ_apply', outer_up (by omega)]
  simp [faceNext]

theorem outer_closes {last : ℕ} (positive : 0 < last) :
    (faceNext last)^[last + 2] (.out 0) = .out 0 := by
  rw [show last + 2 = (last + 1) + 1 by omega, Function.iterate_succ_apply', outer_back positive]
  simp [faceNext]

theorem triangle_closes {last i : ℕ} (bound : i < last) :
    (faceNext last)^[3] (.out (i + 1)) = .out (i + 1) := by
  simp [Function.iterate_succ_apply', faceNext, bound]

def representative (code : Option ℕ) : Dart := .out ((code.map (· + 1)).getD 0)

def facePeriod (last : ℕ) (code : Option ℕ) : ℕ :=
  match code with
  | none => last + 2
  | some _ => 3

theorem code_bound {last : ℕ} {d : Dart} (valid : Valid last d)
    {i : ℕ} (code : faceCode last d = some i) : i < last := by
  cases d with
  | out j => cases j <;> simp_all [faceCode, Valid]
  | back j => by_cases h : j < last <;> simp_all [faceCode]
  | up j => simp [faceCode] at code
  | down j => simp_all [faceCode, Valid]

theorem representative_closes {last : ℕ} (positive : 0 < last) {d : Dart}
    (valid : Valid last d) :
    (faceNext last)^[facePeriod last (faceCode last d)]
      (representative (faceCode last d)) = representative (faceCode last d) := by
  cases code : faceCode last d with
  | none => simpa [facePeriod, representative] using outer_closes positive
  | some i => simpa [facePeriod, representative] using triangle_closes (code_bound valid code)

/-- Every dart of the chosen face is visited within one traversal from its representative. -/
theorem from_representative {last : ℕ} (positive : 0 < last) {d : Dart} (valid : Valid last d) :
    ∃ steps ≤ facePeriod last (faceCode last d),
      (faceNext last)^[steps] (representative (faceCode last d)) = d := by
  cases d with
  | out i =>
    cases i with
    | zero => exact ⟨0, Nat.zero_le _, rfl⟩
    | succ i => exact ⟨0, Nat.zero_le _, rfl⟩
  | back i =>
    by_cases h : i < last
    · exact ⟨2, by simp [facePeriod, faceCode, h],
        by simp [representative, faceCode, faceNext, h, Function.iterate_succ_apply']⟩
    · have eq : i = last := by simp [Valid] at valid; omega
      subst i
      exact ⟨last + 1, by simp [facePeriod, faceCode],
        by simpa [faceCode, representative] using outer_back positive⟩
  | up i =>
    have h : i < last := valid
    exact ⟨i + 1, by simp [facePeriod, faceCode]; omega, outer_up h⟩
  | down i => exact ⟨1, by simp [facePeriod, faceCode], rfl⟩

/-- The code identifies the face orbit, in both directions. -/
theorem same_face_iff_reachable {last : ℕ} (positive : 0 < last) {d e : Dart}
    (hd : Valid last d) (he : Valid last e) :
    faceCode last d = faceCode last e ↔
      ∃ steps < 4 * last + 3, (faceNext last)^[steps] d = e := by
  constructor
  · intro same
    obtain ⟨a, ha, fromD⟩ := from_representative positive hd
    obtain ⟨b, hb, fromE⟩ := from_representative positive he
    rw [← same] at hb fromE
    let period := facePeriod last (faceCode last d)
    change b ≤ period at hb
    have back : (faceNext last)^[period - a] d = representative (faceCode last d) := by
      calc
        (faceNext last)^[period - a] d =
            (faceNext last)^[period - a] ((faceNext last)^[a] (representative (faceCode last d))) :=
          congrArg ((faceNext last)^[period - a]) fromD.symm
        _ = (faceNext last)^[period] (representative (faceCode last d)) := by
          rw [← Function.iterate_add_apply, Nat.sub_add_cancel ha]
        _ = representative (faceCode last d) := representative_closes positive hd
    have periodBound : period ≤ last + 2 := by
      cases code : faceCode last d with
      | none => simp [period, facePeriod, code]
      | some i => simp [period, facePeriod, code]; omega
    exact ⟨b + (period - a), by omega, by rw [Function.iterate_add_apply, back, fromE]⟩
  · rintro ⟨steps, _, step⟩
    rw [← step]
    exact (code_iterate positive hd steps).symm

def darts (last : ℕ) : Finset Dart :=
  ((Finset.range (last + 1)).image Dart.out) ∪ ((Finset.range (last + 1)).image Dart.back) ∪
    ((Finset.range last).image Dart.up) ∪ ((Finset.range last).image Dart.down)

theorem mem_darts {last : ℕ} {d : Dart} : d ∈ darts last ↔ Valid last d := by
  cases d <;> simp [darts, Valid]

theorem image_face_codes (last : ℕ) :
    (darts last).image (faceCode last) = insert none ((Finset.range last).image some) := by
  ext code
  constructor
  · intro h
    obtain ⟨d, member, rfl⟩ := Finset.mem_image.mp h
    cases hcode : faceCode last d with
    | none => simp
    | some i => simpa using code_bound (mem_darts.mp member) hcode
  · intro h
    cases code with
    | none => exact Finset.mem_image.mpr ⟨.out 0, mem_darts.mpr (Nat.zero_le last), rfl⟩
    | some i =>
      have hi : i < last := by simpa using h
      exact Finset.mem_image.mpr ⟨.out (i + 1), mem_darts.mpr (Nat.succ_le_of_lt hi), rfl⟩

/-- One outer face and one triangular face for each vertical segment. -/
theorem face_count (last : ℕ) : ((darts last).image (faceCode last)).card = last + 1 := by
  rw [image_face_codes, Finset.card_insert_of_notMem (by simp)]
  rw [Finset.card_image_of_injective _ (Option.some_injective ℕ), Finset.card_range]

end ThrackleFanBoundary
