import OMAReductions.R_Erdos1072_erdos_1072_parts_ii_R2
import Mathlib

open Filter Set
open scoped Topology

theorem OMA.solution : OMA.R_Erdos1072_erdos_1072_parts_ii_R2.H1 := by
  rintro ⟨P, hP1, hP2, hP3⟩
  refine ⟨P, hP1, hP2, ?_⟩
  rw [tendsto_order]
  refine ⟨fun a ha => Filter.Eventually.of_forall (fun p => lt_of_lt_of_le ha (by positivity)),
    fun a ha => ?_⟩
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / a)
  have hpos : ∀ᶠ p in atTop ⊓ 𝓟 P, (1 : ℕ) ≤ p :=
    (Filter.eventually_ge_atTop 1).filter_mono inf_le_left
  filter_upwards [hP3 M, hpos] with p hp hp1
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp1
  have hcast : (M : ℝ) * Erdos1072.f p ≤ p := by exact_mod_cast hp
  have hMa : 1 < a * M := by
    rw [div_lt_iff₀ ha] at hM
    linarith
  rw [div_lt_iff₀ hp']
  have hf0 : (0 : ℝ) ≤ Erdos1072.f p := Nat.cast_nonneg _
  have h1 : a * ((M : ℝ) * Erdos1072.f p) ≤ a * p := mul_le_mul_of_nonneg_left hcast ha.le
  rcases eq_or_lt_of_le hf0 with h0 | h0
  · rw [← h0]; positivity
  · nlinarith [mul_pos (sub_pos.mpr hMa) h0]
