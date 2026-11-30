import OMAStatements.S_oeis_a191997
import Mathlib

open Finset

namespace OMA.Sol191997

theorem weier {ι : Type*} (s : Finset ι) (x : ι → ℝ) (h0 : ∀ i ∈ s, 0 ≤ x i)
    (h1 : ∀ i ∈ s, x i ≤ 1) : 1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    have ih' := ih (fun i hi => h0 i (mem_insert_of_mem hi)) (fun i hi => h1 i (mem_insert_of_mem hi))
    have hxa0 := h0 a (mem_insert_self a s)
    have hxa1 := h1 a (mem_insert_self a s)
    have hS : 0 ≤ ∑ i ∈ s, x i := sum_nonneg fun i hi => h0 i (mem_insert_of_mem hi)
    nlinarith [mul_le_mul_of_nonneg_left ih' (by linarith : (0 : ℝ) ≤ 1 - x a)]

theorem basel_bound (K : ℕ) (hK : 2 ≤ K) :
    ∑ k ∈ Icc 1 K, (1 / (k : ℝ) ^ 2) ≤ 7 / 4 - 1 / (K : ℝ) := by
  induction K, hK using Nat.le_induction with
  | base => norm_num [sum_Icc_succ_top]
  | succ K hK ih =>
    rw [sum_Icc_succ_top (by omega)]
    have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
    have : 1 / ((K + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (K : ℝ) - 1 / ((K + 1 : ℕ) : ℝ) := by
      push_cast
      have e : 1 / (K : ℝ) - 1 / ((K : ℝ) + 1) = 1 / ((K : ℝ) * ((K : ℝ) + 1)) := by
        field_simp; ring
      rw [e]
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    have ih' : ∑ k ∈ Icc 1 K, (1 / (k : ℝ) ^ 2) ≤ 7 / 4 - 1 / (K : ℝ) := ih
    calc _ ≤ 7 / 4 - 1 / (K : ℝ) + (1 / (K : ℝ) - 1 / ((K + 1 : ℕ) : ℝ)) := add_le_add ih' this
      _ = _ := by ring

theorem basel_sub (T : Finset ℕ) (hT : ∀ k ∈ T, 1 ≤ k) :
    ∑ k ∈ T, (1 / (k : ℝ) ^ 2) ≤ 7 / 4 := by
  set K := max (T.sup id) 2
  have hsub : T ⊆ Icc 1 K := by
    intro k hk
    rw [mem_Icc]
    exact ⟨hT k hk, le_trans (le_sup (f := id) hk) (le_max_left _ _)⟩
  have hK : 2 ≤ K := le_max_right _ _
  calc ∑ k ∈ T, (1 / (k : ℝ) ^ 2) ≤ ∑ k ∈ Icc 1 K, (1 / (k : ℝ) ^ 2) :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ 7 / 4 - 1 / (K : ℝ) := basel_bound K hK
    _ ≤ 7 / 4 := by
        have : (0 : ℝ) ≤ 1 / (K : ℝ) := by positivity
        linarith

theorem prime_odd {j : ℕ} (hj : 2 ≤ j) :
    (OMA.S_oeis_a191997.prime j).Prime ∧ 3 ≤ OMA.S_oeis_a191997.prime j := by
  unfold OMA.S_oeis_a191997.prime
  have hp := Nat.prime_nth_prime (j - 1)
  refine ⟨hp, ?_⟩
  have h1 : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime (j - 1) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
  rw [Nat.nth_prime_zero_eq_two] at h1
  omega

theorem partial_ge (n : ℕ) : 9 / 8 ≤ OMA.S_oeis_a191997.partialProduct n := by
  unfold OMA.S_oeis_a191997.partialProduct
  have hx : ∀ j ∈ Icc 2 n, (0 : ℝ) ≤ (1 / ((OMA.S_oeis_a191997.prime j : ℝ) - 1)) ^ 2 ∧
      (1 / ((OMA.S_oeis_a191997.prime j : ℝ) - 1)) ^ 2 ≤ 1 := by
    intro j hj
    have h3 : (3 : ℝ) ≤ OMA.S_oeis_a191997.prime j := by exact_mod_cast (prime_odd (mem_Icc.1 hj).1).2
    refine ⟨by positivity, ?_⟩
    rw [div_pow, one_pow, div_le_one (by nlinarith)]
    nlinarith
  have hW := weier (Icc 2 n) (fun j => (1 / ((OMA.S_oeis_a191997.prime j : ℝ) - 1)) ^ 2)
    (fun j hj => (hx j hj).1) (fun j hj => (hx j hj).2)
  -- k_j = (p_j - 1) / 2
  let kf : ℕ → ℕ := fun j => (OMA.S_oeis_a191997.prime j - 1) / 2
  have hk : ∀ j ∈ Icc 2 n, (OMA.S_oeis_a191997.prime j : ℝ) - 1 = 2 * (kf j : ℝ) ∧ 1 ≤ kf j := by
    intro j hj
    obtain ⟨hpr, h3⟩ := prime_odd (mem_Icc.1 hj).1
    have hodd : OMA.S_oeis_a191997.prime j % 2 = 1 := by
      rcases hpr.eq_two_or_odd with h | h
      · omega
      · exact h
    have : OMA.S_oeis_a191997.prime j = 2 * kf j + 1 := by simp only [kf]; omega
    refine ⟨?_, by simp only [kf]; omega⟩
    rw [this]; push_cast; ring
  have hinj : Set.InjOn kf (Icc 2 n) := by
    intro a ha b hb hab
    have ea := (hk a ha).1
    have eb := (hk b hb).1
    have : (OMA.S_oeis_a191997.prime a : ℝ) = OMA.S_oeis_a191997.prime b := by
      have : (kf a : ℝ) = kf b := by exact_mod_cast hab
      linarith
    have hpab : OMA.S_oeis_a191997.prime a = OMA.S_oeis_a191997.prime b := by exact_mod_cast this
    have ha2 := (mem_Icc.1 ha).1
    have hb2 := (mem_Icc.1 hb).1
    simp only [OMA.S_oeis_a191997.prime] at hpab
    have := Nat.nth_injective Nat.infinite_setOfPred_prime hpab
    omega
  have hsum : ∑ j ∈ Icc 2 n, (1 / ((OMA.S_oeis_a191997.prime j : ℝ) - 1)) ^ 2 ≤ 7 / 16 := by
    have e : ∑ j ∈ Icc 2 n, (1 / ((OMA.S_oeis_a191997.prime j : ℝ) - 1)) ^ 2 =
        ∑ k ∈ (Icc 2 n).image kf, (1 / 4) * (1 / (k : ℝ) ^ 2) := by
      rw [sum_image hinj]
      refine sum_congr rfl fun j hj => ?_
      rw [(hk j hj).1]
      have : (kf j : ℝ) ≠ 0 := by
        have := (hk j hj).2
        positivity
      field_simp
      ring
    rw [e, ← mul_sum]
    have hb := basel_sub ((Icc 2 n).image kf) (by
      intro k hk'
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hk'
      exact (hk j hj).2)
    linarith
  linarith

theorem const_le : OMA.S_oeis_a191997.twinPrimeConstant ≤ 1 := by
  unfold OMA.S_oeis_a191997.twinPrimeConstant
  set g : Nat.Primes → ℝ := fun p => if (p : ℕ) = 2 then 1
    else 1 - (1 / (((p : ℕ) : ℝ) - 1)) ^ 2 with hg
  have hg01 : ∀ p, 0 ≤ g p ∧ g p ≤ 1 := by
    intro p
    simp only [hg]
    split_ifs with h
    · norm_num
    · have h2 : 2 ≤ (p : ℕ) := p.2.two_le
      have h3 : (3 : ℝ) ≤ ((p : ℕ) : ℝ) := by
        have : 3 ≤ (p : ℕ) := by omega
        exact_mod_cast this
      have hpos : (0 : ℝ) ≤ (1 / (((p : ℕ) : ℝ) - 1)) ^ 2 := by positivity
      have hle : (1 / (((p : ℕ) : ℝ) - 1)) ^ 2 ≤ 1 := by
        rw [div_pow, one_pow, div_le_one (by nlinarith)]
        nlinarith
      constructor <;> linarith
  by_cases hm : Multipliable g
  · exact le_of_tendsto' hm.hasProd fun s =>
      prod_le_one (fun p _ => (hg01 p).1) (fun p _ => (hg01 p).2)
  · rw [tprod_eq_one_of_not_multipliable hm]

end OMA.Sol191997

open OMA.Sol191997 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a191997.main) := by
  intro h
  have := ge_of_tendsto' h partial_ge
  have := const_le
  linarith
