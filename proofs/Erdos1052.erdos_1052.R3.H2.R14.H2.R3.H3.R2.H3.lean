import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R3_H3_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R3.H2.R14.H2.R3.H3.R2.H3
-- Proof: for even p the number p^e + 1 is odd. For odd p and even e, p^e is an odd square, so p^e + 1 = 2 mod 4.
-- For odd p and odd e with v = v_2(p + 1): 2^(v+1) divides p^2 - 1 = (p + 1)(p - 1), so p^e = p mod 2^(v+1) and
-- 2^(v+1) does not divide p^e + 1.

namespace OMA.Step_Erdos1052_R14_R2_H3

theorem v2PowAddOne : ∀ p e : ℕ, 0 < e →
    padicValNat 2 (p ^ e + 1) ≤ if Odd e then padicValNat 2 (p + 1) else 1 := by
  intro p e he
  rcases Nat.even_or_odd p with hpe | hpo
  · -- p even: p^e + 1 is odd
    have : ¬ 2 ∣ p ^ e + 1 := by
      have h2 : 2 ∣ p ^ e := (even_iff_two_dvd.1 hpe).pow (by omega)
      omega
    rw [padicValNat.eq_zero_of_not_dvd this]
    exact Nat.zero_le _
  · rcases Nat.even_or_odd e with hee | heo
    · rw [if_neg (Nat.not_odd_iff_even.2 hee)]
      obtain ⟨j, rfl⟩ := hee
      have hsq : (p ^ (j + j)) % 4 = 1 := by
        rw [← two_mul, pow_mul, Nat.pow_mod]
        have : p % 4 = 1 ∨ p % 4 = 3 := by
          rcases hpo with ⟨t, rfl⟩; omega
        have h2 : (p ^ 2) % 4 = 1 := by
          rw [Nat.pow_mod]; rcases this with h | h <;> rw [h]
        rw [h2]; simp
      by_contra hcon
      push Not at hcon
      have : 2 ^ 2 ∣ p ^ (j + j) + 1 := by
        rw [padicValNat_dvd_iff_le (by omega)]; omega
      omega
    · rw [if_pos heo]
      set v := padicValNat 2 (p + 1) with hv
      have hvdvd : 2 ^ v ∣ p + 1 := pow_padicValNat_dvd
      have hnot : ¬ 2 ^ (v + 1) ∣ p + 1 := pow_succ_padicValNat_not_dvd (by omega)
      have hp1 : 1 ≤ p := by rcases hpo with ⟨t, rfl⟩; omega
      have hpm1 : 2 ∣ p - 1 := by rcases hpo with ⟨t, rfl⟩; exact ⟨t, by omega⟩
      have hsq : p ^ 2 ≡ 1 [MOD 2 ^ (v + 1)] := by
        apply Nat.ModEq.symm
        rw [Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hp1)]
        have : p ^ 2 - 1 = (p + 1) * (p - 1) := by
          rw [show (1 : ℕ) = 1 ^ 2 by norm_num, Nat.sq_sub_sq]; ring_nf
        rw [this, pow_succ]
        exact mul_dvd_mul hvdvd hpm1
      obtain ⟨j, rfl⟩ := heo
      have hpow : p ^ (2 * j + 1) ≡ p [MOD 2 ^ (v + 1)] := by
        rw [show p ^ (2 * j + 1) = (p ^ 2) ^ j * p by ring]
        have := (hsq.pow j).mul_right p
        rwa [one_pow, one_mul] at this
      by_contra hcon
      push Not at hcon
      have hd : 2 ^ (v + 1) ∣ p ^ (2 * j + 1) + 1 := by
        rw [padicValNat_dvd_iff_le (by omega)]; omega
      apply hnot
      have := (hpow.add_right 1)
      exact (Nat.ModEq.dvd_iff this (dvd_refl _)).1 hd

end OMA.Step_Erdos1052_R14_R2_H3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R3_H3_R2.H3 :=
  OMA.Step_Erdos1052_R14_R2_H3.v2PowAddOne
