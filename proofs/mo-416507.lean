import OMAStatements.S_mo_416507
import Mathlib

open OMA.S_mo_416507 Finset

namespace OMA.Sol416507

theorem P_pos (k : ℕ) : 0 < primeProd k := by
  unfold primeProd
  exact Finset.prod_pos fun i _ => (Nat.prime_nth_prime i).pos

theorem mem_odd {k p : ℕ} (hp : p ∈ oddPrimes k) : p.Prime ∧ p ∣ primeProd k ∧ 2 < p := by
  unfold oddPrimes at hp
  rw [mem_filter, Nat.mem_primeFactors] at hp
  exact ⟨hp.1.1, hp.1.2.1, hp.2⟩

theorem dvd_iff_prod {k j : ℕ} {D : Finset ℕ} (hD : D ⊆ oddPrimes k) :
    (∀ p ∈ D, p ∣ j) ↔ (∏ p ∈ D, p) ∣ j := by
  constructor
  · intro h
    exact Finset.prod_primes_dvd j (fun a ha => (mem_odd (hD ha)).1.prime) h
  · intro h p hp
    exact (Finset.dvd_prod_of_mem _ hp).trans h

noncomputable def dd (p : ℕ) : ℝ := 1 / ((p : ℝ) - 2)

theorem f_expand (k j : ℕ) :
    f k j = ∑ D ∈ (oddPrimes k).powerset,
      if (∏ p ∈ D, p) ∣ j then ∏ p ∈ D, dd p else 0 := by
  unfold f
  rw [prod_filter]
  have : ∀ p ∈ oddPrimes k, (if p ∣ j then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1) =
      1 + (if p ∣ j then dd p else 0) := by
    intro p hp
    have h2 := (mem_odd hp).2.2
    have : (p : ℝ) - 2 ≠ 0 := by
      have : (2 : ℝ) < p := by exact_mod_cast h2
      linarith
    split_ifs
    · unfold dd; field_simp; ring
    · simp
  rw [prod_congr rfl this, prod_one_add]
  refine sum_congr rfl fun D hD => ?_
  rw [prod_ite_zero]
  rw [mem_powerset] at hD
  simp only [dvd_iff_prod hD]

theorem sum_period (k : ℕ) :
    ∑ i ∈ range (primeProd k), f k (i + 1) =
      (primeProd k : ℝ) * ∏ p ∈ oddPrimes k, (1 + dd p / p) := by
  simp_rw [f_expand]
  rw [sum_comm, prod_one_add, mul_sum]
  refine sum_congr rfl fun D hD => ?_
  rw [mem_powerset] at hD
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, Nat.card_multiples]
  have hdvd : (∏ p ∈ D, p) ∣ primeProd k :=
    (dvd_iff_prod hD).1 fun p hp => (mem_odd (hD hp)).2.1
  have hne : ((∏ p ∈ D, p : ℕ) : ℝ) ≠ 0 := by
    rw [Nat.cast_prod]
    exact prod_ne_zero_iff.2 fun p hp => by
      exact_mod_cast (mem_odd (hD hp)).1.ne_zero
  rw [Nat.cast_div hdvd hne, prod_div_distrib, Nat.cast_prod]
  field_simp

theorem const_eq (k : ℕ) : ∏ p ∈ oddPrimes k, (1 + dd p / p) = (twinConst k)⁻¹ := by
  unfold twinConst
  rw [← prod_inv_distrib]
  refine prod_congr rfl fun p hp => ?_
  have h2 : (2 : ℝ) < p := by exact_mod_cast (mem_odd hp).2.2
  have a1 : (p : ℝ) - 2 ≠ 0 := by linarith
  have a2 : (p : ℝ) - 1 ≠ 0 := by linarith
  have a3 : (p : ℝ) ≠ 0 := by linarith
  have a4 : 1 - 1 / (p : ℝ) = ((p : ℝ) - 1) / p := by field_simp
  rw [a4]
  unfold dd
  field_simp
  ring

theorem f_periodic (k j : ℕ) : f k (j + primeProd k) = f k j := by
  unfold f
  congr 1
  exact filter_congr fun p hp => Nat.dvd_add_left (mem_odd hp).2.1

theorem f_shift (k q x : ℕ) : f k (q * primeProd k + x + 1) = f k (x + 1) := by
  induction q with
  | zero => simp
  | succ q ih2 =>
    rw [show (q + 1) * primeProd k + x + 1 = (q * primeProd k + x + 1) + primeProd k by ring,
      f_periodic, ih2]

theorem sum_mul_period (k q : ℕ) :
    ∑ i ∈ range (q * primeProd k), f k (i + 1) =
      q * ∑ i ∈ range (primeProd k), f k (i + 1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [add_mul, one_mul, sum_range_add, ih]
    simp only [f_shift]
    push_cast
    ring

theorem Icc_range (k m : ℕ) : ∑ j ∈ Icc 1 m, f k j = ∑ i ∈ range m, f k (i + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

end OMA.Sol416507

open OMA.Sol416507 in
theorem OMA.solution : type_of% @OMA.S_mo_416507.main := by
  intro k
  set P := primeProd k with hP
  have hPpos : 0 < P := P_pos k
  set S := ∑ i ∈ range P, f k (i + 1) with hS
  have hT : (twinConst k)⁻¹ = S / P := by
    rw [hS, sum_period, const_eq]
    field_simp
    rfl
  refine ⟨∑ i ∈ range P, |f k (i + 1)| + |S|, fun m hm => ?_⟩
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hPR : (0 : ℝ) < P := by exact_mod_cast hPpos
  have hdecomp : m = m / P * P + m % P := by
    have := Nat.div_add_mod m P
    rw [mul_comm] at this
    omega
  have hsum : ∑ j ∈ Icc 1 m, f k j = (m / P : ℕ) * S + ∑ i ∈ range (m % P), f k (i + 1) := by
    rw [Icc_range]
    conv_lhs => rw [hdecomp]
    rw [sum_range_add, sum_mul_period]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    exact f_shift k _ x
  have hmcast : (m : ℝ) = (m / P : ℕ) * P + (m % P : ℕ) := by exact_mod_cast hdecomp
  set R := ∑ i ∈ range (m % P), f k (i + 1)
  have hr : ((m % P : ℕ) : ℝ) ≤ P := by exact_mod_cast (Nat.mod_lt m hPpos).le
  have key : eps k m = (R - (m % P : ℕ) * S / P) / m := by
    unfold eps
    rw [hsum, hT]
    field_simp
    rw [hmcast]
    ring
  rw [key, abs_div, abs_of_pos hmR]
  apply div_le_div_of_nonneg_right _ hmR.le
  have hR : |R| ≤ ∑ i ∈ range P, |f k (i + 1)| := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (Nat.mod_lt m hPpos).le)
      fun _ _ _ => abs_nonneg _
  have hrS : |((m % P : ℕ) : ℝ) * S / P| ≤ |S| := by
    rw [abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hPR]
    rw [div_le_iff₀ hPR]
    nlinarith [abs_nonneg S]
  exact (abs_sub _ _).trans (add_le_add hR hrS)
