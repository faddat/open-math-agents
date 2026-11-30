import OMAStatements.S_mo_191704
import Mathlib

open OMA.S_mo_191704 Set

private theorem wr_eq : wronskian (fun _ => (1 : ℝ)) Real.cos = fun x => -Real.sin x := by
  funext x
  simp [wronskian, Real.deriv_cos']

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_191704.main) := by
  intro h
  have key := h (-1) 1 (fun _ => 0) 0 1 (fun _ => 1) Real.cos 0 continuousOn_const
    (by norm_num)
    (by
      intro x _
      refine ⟨?_, ?_⟩
      · simpa using hasDerivAt_const x (1 : ℝ)
      · simpa using hasDerivAt_const x (0 : ℝ))
    (by
      intro x _
      refine ⟨?_, ?_⟩
      · rw [Real.deriv_cos']
        exact Real.hasDerivAt_cos x
      · rw [Real.deriv_cos']
        exact (Real.hasDerivAt_sin x).neg.congr_deriv (by ring))
    (by norm_num)
    (by simp [wronskian, Real.deriv_cos'])
  rw [wr_eq] at key
  have : deriv (fun x => -Real.sin x) 0 = -1 := by
    exact ((Real.hasDerivAt_sin 0).neg.deriv).trans (by simp)
  rw [this] at key
  norm_num at key
