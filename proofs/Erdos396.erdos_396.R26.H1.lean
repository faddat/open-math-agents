import OMAReductions.R_Erdos396_erdos_396_R26
import Mathlib

-- Step Erdos396.erdos_396.R26.H1: Kummer carry count, Legendre sums and digit-sum identities for
-- the central binomial coefficient and the falling factorial, and the digit-sum criterion.
-- Credit: @faddat

/-!
Legendre in digit-sum form, `(p - 1) v_p(m!) + s_p(m) = m`, applied to `(2n)! = C(2n, n) n! n!` and
`n! = (n - k - 1)! * n.descFactorial (k + 1)`; Kummer (`Nat.factorization_choose'`) for the carry
count; Legendre's sum (`Nat.factorization_factorial`) for the falling factorial; and
`Nat.factorization_le_iff_dvd` for the criterion (multiply by `p - 1 > 0`).
-/

namespace OMA.E396R26H1

theorem leg (p m : ℕ) (hp : p.Prime) :
    (p - 1) * (m.factorial).factorization p + (p.digits m).sum = m := by
  haveI := Fact.mk hp
  rw [Nat.factorization_def _ hp, sub_one_mul_padicValNat_factorial]
  have := Nat.digit_sum_le p m
  omega

theorem dfne {k n : ℕ} (hkn : k < n) : n.descFactorial (k + 1) ≠ 0 := by
  rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega

theorem vdf_split (k n p : ℕ) (hkn : k < n) :
    (n.factorial).factorization p =
      ((n - (k + 1)).factorial).factorization p + (n.descFactorial (k + 1)).factorization p := by
  rw [← Nat.factorial_mul_descFactorial (by omega : k + 1 ≤ n),
    Nat.factorization_mul (Nat.factorial_ne_zero _) (dfne hkn), Finsupp.add_apply]

theorem vcb_split (n p : ℕ) :
    ((2 * n).factorial).factorization p =
      (n.centralBinom).factorization p + 2 * (n.factorial).factorization p := by
  have h := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n)
  rw [show 2 * n - n = n by omega] at h
  rw [← h, Nat.centralBinom_eq_two_mul_choose,
    Nat.factorization_mul (mul_ne_zero (Nat.choose_ne_zero_iff.mpr (by omega)) (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _),
    Nat.factorization_mul (Nat.choose_ne_zero_iff.mpr (by omega)) (Nat.factorial_ne_zero _)]
  simp only [Finsupp.add_apply]
  ring

theorem vcb (n p : ℕ) (hp : p.Prime) :
    (n.centralBinom).factorization p =
      ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := by
  have hc : n.centralBinom = (n + n).choose n := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
  rw [hc, Nat.factorization_choose' (b := Nat.log p (2 * n) + 1) hp (by rw [← two_mul]; omega)]
  congr 1
  apply Finset.filter_congr
  intro j _
  omega

theorem dig_cb (n p : ℕ) (hp : p.Prime) :
    (p - 1) * (n.centralBinom).factorization p + (p.digits (2 * n)).sum =
      2 * (p.digits n).sum := by
  have h1 := leg p (2 * n) hp
  have h2 := leg p n hp
  rw [vcb_split n p] at h1
  generalize p - 1 = q at h1 h2 ⊢
  generalize (n.centralBinom).factorization p = c at h1 ⊢
  generalize (n.factorial).factorization p = f at h1 h2
  have e : q * (c + 2 * f) = q * c + 2 * (q * f) := by ring
  rw [e] at h1
  omega

theorem dig_df (k n p : ℕ) (hkn : k < n) (hp : p.Prime) :
    (p - 1) * (n.descFactorial (k + 1)).factorization p + (p.digits n).sum =
      (k + 1) + (p.digits (n - (k + 1))).sum := by
  have h1 := leg p n hp
  have h2 := leg p (n - (k + 1)) hp
  rw [vdf_split k n p hkn] at h1
  generalize p - 1 = q at h1 h2 ⊢
  generalize (n.descFactorial (k + 1)).factorization p = d at h1 ⊢
  generalize ((n - (k + 1)).factorial).factorization p = r at h1 h2
  have e : q * (r + d) = q * r + q * d := by ring
  rw [e] at h1
  omega

theorem leg_sum (k n p : ℕ) (hkn : k < n) (hp : p.Prime) :
    (n.descFactorial (k + 1)).factorization p =
      ∑ i ∈ Finset.Ico 1 (Nat.log p (2 * n) + 1), (n / p ^ i - (n - (k + 1)) / p ^ i) := by
  have hb : Nat.log p n < Nat.log p (2 * n) + 1 :=
    Nat.lt_succ_of_le (Nat.log_mono_right (by omega))
  have hb' : Nat.log p (n - (k + 1)) < Nat.log p (2 * n) + 1 :=
    Nat.lt_succ_of_le (Nat.log_mono_right (by omega))
  have h := vdf_split k n p hkn
  rw [Nat.factorization_factorial hp hb, Nat.factorization_factorial hp hb'] at h
  rw [Finset.sum_tsub_distrib _ (fun i _ => Nat.div_le_div_right (by omega))]
  omega

end OMA.E396R26H1

open OMA.E396R26H1 in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R26.H1 := by
  intro k n hkn
  refine ⟨fun p hp => ⟨vcb n p hp, leg_sum k n p hkn hp, dig_cb n p hp, dig_df k n p hkn hp⟩, ?_⟩
  rw [← Nat.factorization_le_iff_dvd (dfne hkn) (Nat.centralBinom_ne_zero n), Finsupp.le_def]
  constructor
  · intro h p hp
    have h1 := dig_cb n p hp
    have h2 := dig_df k n p hkn hp
    have h3 : (p - 1) * (n.descFactorial (k + 1)).factorization p ≤
        (p - 1) * (n.centralBinom).factorization p := Nat.mul_le_mul_left _ (h p)
    omega
  · intro h p
    by_cases hp : p.Prime
    · have h1 := dig_cb n p hp
      have h2 := dig_df k n p hkn hp
      have h3 := h p hp
      have hq : 0 < p - 1 := by have := hp.two_le; omega
      apply le_of_mul_le_mul_left _ hq
      omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
