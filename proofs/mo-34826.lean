import OMAStatements.S_mo_34826
import Mathlib

namespace OMA.P_mo_34826
open OMA.S_mo_34826

variable {R : Type*} [CommRing R]

lemma step_local (P Q : ℕ → LaurentPolynomial R) (n : ℕ) (hn : 0 < n)
    (h : ∀ m, 0 < m → m < n → P m = Q m) : step P n = step Q n := by
  unfold step
  refine Finset.sum_congr rfl (fun d hd => ?_)
  have hd1 : d ≠ 1 := (Finset.mem_erase.1 hd).1
  have hdv : d ∣ n := Nat.dvd_of_mem_divisors (Finset.mem_erase.1 hd).2
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdv hn
  have hd2 : 2 ≤ d := by omega
  rw [h (n / d) (Nat.div_pos (Nat.le_of_dvd hn hdv) hd0) (Nat.div_lt_self hn (by omega))]

lemma step_zero_of_lt (P : ℕ → LaurentPolynomial R) :
    ∀ k n, 0 < n → n < 2 ^ k → (step^[k] P) n = 0 := by
  intro k
  induction k with
  | zero => intro n h1 h2; simp at h2; omega
  | succ k ih =>
    intro n h1 h2
    rw [Function.iterate_succ_apply']
    show (∑ d ∈ n.divisors.erase 1, weight d * dilate d ((step^[k] P) (n / d))) = 0
    refine Finset.sum_eq_zero (fun d hd => ?_)
    have hd1 : d ≠ 1 := (Finset.mem_erase.1 hd).1
    have hdv : d ∣ n := Nat.dvd_of_mem_divisors (Finset.mem_erase.1 hd).2
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdv h1
    have hd2 : 2 ≤ d := by omega
    have hpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd h1 hdv) hd0
    have hlt : n / d < 2 ^ k := by
      rw [Nat.div_lt_iff_lt_mul hd0]
      rw [pow_succ] at h2
      nlinarith
    rw [ih (n / d) hpos hlt, map_zero, mul_zero]

lemma step_lin (s : Finset ℕ) (c : ℕ → LaurentPolynomial R)
    (f : ℕ → ℕ → LaurentPolynomial R) (n : ℕ) (hc : ∀ k d, dilate d (c k) = c k) :
    step (fun j => ∑ k ∈ s, c k * f k j) n = ∑ k ∈ s, c k * step (f k) n := by
  unfold step
  simp only [map_sum, map_mul, hc, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun d _ => ?_))
  ring

lemma dilate_negpow (k d : ℕ) : dilate d ((-1 : LaurentPolynomial R) ^ k) = (-1) ^ k := by
  simp [map_pow, map_neg, map_one]

lemma telescope (a : ℕ → LaurentPolynomial R) (N : ℕ) :
    ∑ k ∈ Finset.range N, (-1 : LaurentPolynomial R) ^ k * a k +
      ∑ k ∈ Finset.range N, (-1 : LaurentPolynomial R) ^ k * a (k + 1) =
      (if N = 0 then 0 else a 0) - (if N = 0 then 0 else (-1) ^ N * a N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · have hN' : N ≠ 0 := by omega
      simp only [hN', if_false, Nat.succ_ne_zero] at ih ⊢
      linear_combination ih
lemma dilate_one (x : LaurentPolynomial R) : dilate 1 x = x := by
  simp [dilate]

end OMA.P_mo_34826

open OMA.S_mo_34826 OMA.P_mo_34826 in
theorem OMA.solution : type_of% @OMA.S_mo_34826.main := by
  intro R _ F L hyp n hn
  set L' : ℕ → LaurentPolynomial R := fun j => Polynomial.toLaurent (L j) with hL'
  set F' : ℕ → LaurentPolynomial R := fun j => Polynomial.toLaurent (F j) with hF'
  set S : ℕ → LaurentPolynomial R := fun j =>
    ∑ k ∈ Finset.range n, (-1 : LaurentPolynomial R) ^ k * (step^[k] L') j with hSdef
  have hF : ∀ m, 0 < m → F' m + step F' m = L' m := by
    intro m hm
    have := hyp m hm
    rw [← Finset.add_sum_erase _ _ (Nat.one_mem_divisors.2 hm.ne')] at this
    rw [show L' m = Polynomial.toLaurent (L m) from rfl, ← this]
    congr 1
    simp [weight, dilate_one, F']
  have hS : ∀ m, 0 < m → m < 2 ^ n → S m + step S m = L' m := by
    intro m hm hm2
    have hl := step_lin (Finset.range n) (fun k => (-1 : LaurentPolynomial R) ^ k)
      (fun k => step^[k] L') m (fun k d => dilate_negpow k d)
    rw [hSdef, hl]
    have ht := telescope (fun k => (step^[k] L') m) n
    simp only [Function.iterate_succ_apply'] at ht
    rw [ht]
    simp [hn.ne', step_zero_of_lt L' n m hm hm2]
  have hmain : ∀ m, 0 < m → m ≤ n → F' m = S m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm hmn
      have h1 := hF m hm
      have h2 := hS m hm (lt_of_le_of_lt hmn Nat.lt_two_pow_self)
      have h3 : step F' m = step S m :=
        step_local F' S m hm (fun k hk hkm => ih k hkm hk (by omega))
      rw [h3] at h1
      linear_combination h1 - h2
  exact hmain n hn le_rfl
