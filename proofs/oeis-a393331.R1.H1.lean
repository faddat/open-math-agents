import OMAReductions.R_oeis_a393331_R1
import Mathlib

/-!
# Proof of `oeis-a393331.R1.H1`

If `dist k = 0`, every digit `d < 10` occurs in `2^k` exactly `L/10` times, `L` the number of
digits. Then `10 · (digit sum) = 45 L`, so the digit sum is divisible by `9`, hence so is `2^k`
(casting out nines), which is impossible.
-/

open OMA.S_oeis_a393331 in
theorem OMA.solution : OMA.R_oeis_a393331_R1.H1 := by
  intro k hk
  set D := Nat.digits 10 (2 ^ k) with hD
  have hLpos : 0 < D.length :=
    List.length_pos_of_ne_nil (Nat.digits_ne_nil_iff_ne_zero.mpr (by positivity))
  have hLR : (0 : ℝ) < D.length := by exact_mod_cast hLpos
  have hsum : ∑ d ∈ Finset.range 10, (proportion k d - 1 / 10) ^ 2 = 0 := by
    unfold OMA.S_oeis_a393331.dist at hk
    rwa [Real.sqrt_eq_zero (Finset.sum_nonneg (fun _ _ => sq_nonneg _))] at hk
  have hc : ∀ d ∈ Finset.range 10, 10 * D.count d = D.length := by
    intro d hd
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).1 hsum d hd
    have h2 : proportion k d = 1 / 10 := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0
      linarith
    unfold proportion at h2
    rw [← hD, div_eq_iff hLR.ne'] at h2
    have h3 : ((10 * D.count d : ℕ) : ℝ) = (D.length : ℝ) := by push_cast; linarith
    exact_mod_cast h3
  have hsub : D.toFinset ⊆ Finset.range 10 := by
    intro x hx
    rw [List.mem_toFinset] at hx
    exact Finset.mem_range.2 (Nat.digits_lt_base (by norm_num) hx)
  have hds := Finset.sum_list_count_of_subset D (Finset.range 10) hsub
  have h45 : 10 * D.sum = 45 * D.length := by
    rw [hds, Finset.mul_sum]
    calc ∑ i ∈ Finset.range 10, 10 * (D.count i • i)
        = ∑ i ∈ Finset.range 10, D.length * i := by
          refine Finset.sum_congr rfl (fun i hi => ?_)
          rw [smul_eq_mul, ← mul_assoc, hc i hi]
      _ = 45 * D.length := by
          rw [← Finset.mul_sum]
          simp [Finset.sum_range_succ]
          ring
  have h9 : 9 ∣ D.sum := by omega
  have hmod := Nat.modEq_nine_digits_sum (2 ^ k)
  rw [← hD] at hmod
  have h92 : 9 ∣ 2 ^ k := by
    have e : 2 ^ k % 9 = D.sum % 9 := hmod
    apply Nat.dvd_of_mod_eq_zero
    omega
  have h3 : 3 ∣ 2 ^ k := (show (3 : ℕ) ∣ 9 by norm_num).trans h92
  have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3
  omega
