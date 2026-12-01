import OMAReductions.R_Erdos80_erdos_80_parts_ii_R1_H2_R1
import Mathlib

/-!
# Erdos80.erdos_80.parts.ii.R1.H2.R1.H1: exponential order bound gives log n = O(f c n)

For large n an admissible graph exists, so f c n is attained by some admissible G, and then
n < 2^(M f), whence log n < M f log 2 ≤ M f.
-/

open Erdos80 Filter SimpleGraph Asymptotics

theorem OMA.solution : OMA.R_Erdos80_erdos_80_parts_ii_R1_H2_R1.H1 := by
  intro h c hc hc4
  obtain ⟨M, hM, hev⟩ := h c hc hc4
  refine IsBigO.of_bound (M : ℝ) ?_
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
  obtain ⟨⟨G0, inst0, hG0⟩, hall⟩ := hn
  classical
  have hne : {m | ∃ G : SimpleGraph (Fin n), Admissible c G ∧ bookNumber G = m}.Nonempty := by
    refine ⟨_, G0, ?_, rfl⟩
    convert hG0
  have hmem := Nat.sInf_mem hne
  obtain ⟨G, hG, hb⟩ := hmem
  have hlt := hall G (by convert hG)
  have hbf : bookNumber G = f c n := by
    rw [f]
    convert hb
  rw [hbf] at hlt
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog0, abs_of_nonneg (Nat.cast_nonneg _)]
  have h1 : Real.log n < Real.log ((2 : ℝ) ^ (M * f c n)) :=
    Real.log_lt_log hn0 (by exact_mod_cast hlt)
  rw [Real.log_pow] at h1
  have h2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have h0 : (0 : ℝ) ≤ ((M * f c n : ℕ) : ℝ) := Nat.cast_nonneg _
  have : ((M * f c n : ℕ) : ℝ) * Real.log 2 ≤ ((M * f c n : ℕ) : ℝ) := by
    nlinarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  push_cast at h1 this
  linarith
