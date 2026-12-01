import OMAReductions.R_Erdos396_erdos_396_R18
import Mathlib

-- Step Erdos396.erdos_396.R18.H1 by faddat (claude-code, claude-opus-5-5)
-- The double-factorial identity by induction with (n + 1) C(n + 1) = 2 (2 n + 1) C(n), and
-- Kummer at p = 2: when 2 ^ B divides n + 1 the low B binary digits of n are ones, so adding n to
-- itself carries at every position 1, ..., B.

namespace O6e396r18

theorem mod_iff (x r : ℕ) (hr : 2 ≤ r) : x % r = r - 1 ↔ r ∣ 1 + x := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < r)]
  have hs := Nat.mod_lt x (by omega : 0 < r)
  generalize x % r = s at hs ⊢
  constructor
  · rintro rfl
    rw [show 1 + (r - 1) = r by omega, Nat.mod_self]
  · intro h
    by_contra hne
    rw [Nat.mod_eq_of_lt (by omega)] at h
    omega

theorem double (n : ℕ) :
    n.factorial * n.centralBinom = 2 ^ n * ∏ j ∈ Finset.range n, (2 * j + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Nat.succ_mul_centralBinom_succ n
    calc (n + 1).factorial * (n + 1).centralBinom
        = n.factorial * ((n + 1) * (n + 1).centralBinom) := by rw [Nat.factorial_succ]; ring
      _ = 2 * (2 * n + 1) * (n.factorial * n.centralBinom) := by rw [h]; ring
      _ = 2 ^ (n + 1) * ∏ j ∈ Finset.range (n + 1), (2 * j + 1) := by
          rw [ih, Finset.prod_range_succ, pow_succ]; ring

theorem two_pow (B n : ℕ) (h : 2 ^ B ∣ n + 1) : 2 ^ B ∣ n.centralBinom := by
  rcases Nat.eq_zero_or_pos B with rfl | hB
  · simp
  have hn : 1 ≤ n := by
    by_contra h0
    have : n = 0 := by omega
    subst this
    have := Nat.le_of_dvd (by norm_num) h
    have : 2 ≤ 2 ^ B := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) hB
    omega
  have hBle : B ≤ Nat.log 2 (n + n) := by
    apply Nat.le_log_of_pow_le (by norm_num)
    have := Nat.le_of_dvd (by omega) h
    omega
  rw [Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (Nat.centralBinom_ne_zero n),
    Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' (b := Nat.log 2 (n + n) + 1) Nat.prime_two (by omega)]
  calc B = (Finset.Ico 1 (B + 1)).card := by simp
    _ ≤ _ := by
      apply Finset.card_le_card
      intro i hi
      simp only [Finset.mem_Ico] at hi
      simp only [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨hi.1, by omega⟩, ?_⟩
      have hpi : 2 ≤ 2 ^ i := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi.1
      have hdi : 2 ^ i ∣ 1 + n := by
        rw [add_comm]; exact dvd_trans (pow_dvd_pow 2 (by omega)) h
      have := (mod_iff n (2 ^ i) hpi).mpr hdi
      omega

end O6e396r18

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R18.H1 :=
  ⟨O6e396r18.double, O6e396r18.two_pow⟩
