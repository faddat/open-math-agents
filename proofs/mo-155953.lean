import OMAStatements.S_mo_155953
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_155953.main := by
  refine ⟨fun m => ?_, ?_⟩
  · rw [Nat.find_eq_iff]
    exact ⟨Nat.lt_succ_self m, fun k hk h => by omega⟩
  · have e : (fun m : ℕ => (((m + 1 : ℕ) : ℝ) - m) / Real.sqrt m) = fun m : ℕ => 1 / Real.sqrt m := by
      funext m
      push_cast
      ring
    rw [e]
    have h1 : Filter.Tendsto (fun m : ℕ => Real.sqrt (m : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    refine h1.inv_tendsto_atTop.congr fun m => ?_
    simp only [Pi.inv_apply, one_div]
