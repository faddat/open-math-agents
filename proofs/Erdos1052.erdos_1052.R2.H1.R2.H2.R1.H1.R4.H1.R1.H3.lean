import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1
import Mathlib

/-!
# Proof of `Erdos1052.erdos_1052.R2.H1.R2.H2.R1.H1.R4.H1.R1.H3`

Fermat: for primes `q ≠ p`, `q^(p-1) ≡ 1 (mod p)`, so `q^e ≡ q^(e mod (p-1)) (mod p)`.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4_H1_R1.H3 := by
  intro p q e hp hq hqp hd
  have := Fact.mk hp
  have hq0 : (q : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]  
    intro h
    exact hqp ((Nat.prime_dvd_prime_iff_eq hp hq).mp h).symm
  have hferm : (q : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hq0
  rw [← ZMod.natCast_eq_zero_iff] at hd ⊢
  push_cast at hd ⊢
  rw [← Nat.div_add_mod e (p - 1), pow_add, pow_mul, hferm, one_pow, one_mul]
  exact hd
