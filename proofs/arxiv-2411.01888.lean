import OMAStatements.S_arxiv_2411_01888
import Mathlib

open Finset

lemma gamma_half_aux (n : ℕ) :
    Real.Gamma ((n : ℝ) + 1 / 2) = Real.sqrt Real.pi * ∏ j ∈ range n, ((j : ℝ) + 1 / 2) := by
  induction n with
  | zero => simpa [one_div] using Real.Gamma_one_half_eq
  | succ n ih =>
    rw [prod_range_succ, ← mul_assoc, ← ih]
    have : ((n + 1 : ℕ) : ℝ) + 1 / 2 = ((n : ℝ) + 1 / 2) + 1 := by push_cast; ring
    rw [this, Real.Gamma_add_one (by positivity)]
    ring

lemma prod_reflect_aux (n : ℕ) :
    ∏ i ∈ Icc 1 n, ((n : ℝ) + 1 / 2 - (i : ℝ)) = ∏ j ∈ range n, ((j : ℝ) + 1 / 2) := by
  refine prod_nbij' (fun i => n - i) (fun j => n - j) ?_ ?_ ?_ ?_ ?_
  · intro i hi; simp only [mem_Icc] at hi; simp only [mem_range]; omega
  · intro j hj; simp only [mem_range] at hj; simp only [mem_Icc]; omega
  · intro i hi; simp only [mem_Icc] at hi; omega
  · intro j hj; simp only [mem_range] at hj; omega
  · intro i hi
    simp only [mem_Icc] at hi
    rw [Nat.cast_sub hi.2]; ring

lemma prod_lower_aux (n : ℕ) : (n.factorial : ℝ) / 2 ≤ ∏ j ∈ range (n + 1), ((j : ℝ) + 1 / 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, Nat.factorial_succ]
    push_cast
    have h0 : (0 : ℝ) ≤ n.factorial := by positivity
    nlinarith

lemma prod_upper_aux (n : ℕ) : ∏ j ∈ range n, ((j : ℝ) + 1 / 2) ≤ n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, Nat.factorial_succ]
    push_cast
    have h0 : (0 : ℝ) ≤ ∏ j ∈ range n, ((j : ℝ) + 1 / 2) :=
      prod_nonneg fun j _ => by positivity
    nlinarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2411_01888.main := by
  have hpi1 : 1 ≤ Real.sqrt Real.pi := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by linarith [Real.pi_gt_three])
  have hpi2 : Real.sqrt Real.pi ≤ 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt Real.pi_le_four
  have hfl : ∀ n : ℕ, ⌊(n : ℝ) + 1 / 2⌋₊ = n := by
    intro n
    rw [Nat.floor_eq_iff (by positivity)]
    constructor <;> linarith
  have hcl : ∀ n : ℕ, ⌈(n : ℝ) + 1 / 2⌉₊ = n + 1 := by
    intro n
    rw [Nat.ceil_eq_iff (by omega)]
    push_cast
    constructor <;> linarith
  refine ⟨?_, ?_⟩
  · rintro n - k rfl
    rw [hfl n, gamma_half_aux n, prod_reflect_aux n]
  · rintro k (⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩)
    · rw [Nat.floor_natCast, Nat.ceil_natCast]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      push_cast
      rw [Real.Gamma_nat_eq_factorial]
      have h0 : (0 : ℝ) ≤ m.factorial := by positivity
      constructor <;> linarith
    · rw [hfl n, hcl n, gamma_half_aux n]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      have hl := prod_lower_aux m
      have hu := prod_upper_aux (m + 1)
      have h0 : (0 : ℝ) ≤ m.factorial := by positivity
      have hP : (0 : ℝ) ≤ ∏ j ∈ range (m + 1), ((j : ℝ) + 1 / 2) :=
        prod_nonneg fun j _ => by positivity
      constructor
      · nlinarith
      · nlinarith
