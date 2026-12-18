import Target
import Mathlib

private def vertices : Fin 4 → P30 := ![(0,0), (1,0), (0,1), (1,1)]
private def starts : Fin 4 → Fin 4 := ![0,0,0,1]
private def finishes : Fin 4 → Fin 4 := ![1,2,3,2]
private def curves (i : Fin 4) (t : ℝ) : P30 :=
  ![(t,0), (0,t), (t,t), (1-t,t)] i

private def directions : Fin 4 → P30 := ![(1,0), (0,1), (1,1), (-1,1)]

private theorem hasDeriv (i : Fin 4) (t : ℝ) : HasDerivAt (curves i) (directions i) t := by
  fin_cases i
  · exact (hasDerivAt_id t).prodMk (hasDerivAt_const t (c := (0 : ℝ)))
  · exact (hasDerivAt_const t (c := (0 : ℝ))).prodMk (hasDerivAt_id t)
  · exact (hasDerivAt_id t).prodMk (hasDerivAt_id t)
  · have first : HasDerivAt (fun u : ℝ => 1 - u) (0 - 1) t :=
      (hasDerivAt_const t (c := (1 : ℝ))).sub (hasDerivAt_id t)
    change HasDerivAt (fun x : ℝ => (1 - x, x)) ((-1 : ℝ), 1) t
    simpa using first.prodMk (hasDerivAt_id t)

private noncomputable def meeting : Fin 4 → Fin 4 → ℝ × ℝ := ![
  ![(0,0), (0,0), (0,0), (1,0)],
  ![(0,0), (0,0), (0,0), (1,1)],
  ![(0,0), (0,0), (0,0), (1/2,1/2)],
  ![(0,1), (1,1), (1/2,1/2), (0,0)]
]

theorem four_edge_drawing : possible30 4 4 := by
  have derivEq (i : Fin 4) (t : ℝ) : deriv (curves i) t = directions i :=
    (hasDeriv i t).deriv
  refine ⟨vertices, starts, finishes, curves, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j eq
    fin_cases i <;> fin_cases j <;> norm_num [vertices, Prod.ext_iff] at *
  · decide
  · decide
  · intro i
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · fin_cases i <;> norm_num [curves, vertices, starts]
    · fin_cases i <;> norm_num [curves, vertices, finishes]
    · have down : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t : ℝ => 1 - t) :=
        contDiff_const.sub contDiff_id
      fin_cases i
      · exact contDiff_id.prodMk contDiff_const
      · exact contDiff_const.prodMk contDiff_id
      · exact contDiff_id.prodMk contDiff_id
      · exact down.prodMk contDiff_id
    · intro t _ u _ eq
      fin_cases i
      · exact congrArg Prod.fst eq
      · exact congrArg Prod.snd eq
      · exact congrArg Prod.snd eq
      · exact congrArg Prod.snd eq
    · intro t _
      rw [derivEq]
      fin_cases i <;> norm_num [directions, Prod.ext_iff]
    · intro t ht v eq
      obtain ⟨lo, hi⟩ := ht
      fin_cases i <;> fin_cases v <;>
        norm_num [curves, vertices, Prod.ext_iff] at eq <;> linarith
  · intro i j distinct
    constructor
    · refine ⟨meeting i j, ?_, ?_⟩
      · fin_cases i <;> fin_cases j <;>
          norm_num [meeting, curves, Set.mem_Icc] at *
      · intro z hz
        have eq := hz.2.2
        fin_cases i <;> fin_cases j <;>
          norm_num [meeting, curves, Prod.ext_iff] at * <;> constructor <;> linarith
    · intro t _ u _ _ r eq
      rw [derivEq, derivEq] at eq
      fin_cases i <;> fin_cases j <;>
        norm_num [directions, Prod.smul_mk, Prod.ext_iff] at * <;> linarith

#print axioms four_edge_drawing
