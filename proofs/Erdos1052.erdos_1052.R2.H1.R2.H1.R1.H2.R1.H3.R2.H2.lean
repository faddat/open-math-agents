import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R1_H3_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R1_H3_R2.H2 := by
  intro p e hp h2 h3 he
  obtain ⟨k, rfl⟩ := he
  have hm : p ^ (2 * k + 1) % 4 = 3 := by
    rw [Nat.pow_mod, h3, pow_succ, pow_mul]
    norm_num [Nat.mul_mod, Nat.pow_mod]
  have hd : 2 ^ 2 ∣ 1 + p ^ (2 * k + 1) := by
    rw [Nat.dvd_iff_mod_eq_zero]; omega
  exact (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).1 hd
