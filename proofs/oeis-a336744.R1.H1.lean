import OMAReductions.R_oeis_a336744_R1
import Mathlib

open OMA.S_oeis_a336744

private lemma ssq_step (b m : ℕ) (hb : 2 ≤ b) (hm : 1 ≤ m) :
    Ssq b m = (m % b) ^ 2 + Ssq b (m / b) := by
  unfold Ssq
  rw [Nat.digits_def' (by omega) (by omega)]
  simp

private lemma ssq_zero (b : ℕ) : Ssq b 0 = 0 := by
  simp [Ssq]

private lemma ssq_pos (b : ℕ) (hb : 2 ≤ b) : ∀ m, 1 ≤ m → 1 ≤ Ssq b m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    rw [ssq_step b m hb hm]
    rcases Nat.eq_zero_or_pos (m / b) with h0 | h0
    · have : m % b = m := by
        have := Nat.div_add_mod m b
        rw [h0] at this
        omega
      rw [this]
      nlinarith
    · have := ih (m / b) (Nat.div_lt_self (by omega) (by omega)) h0
      omega

private lemma ssq2_le : ∀ m, Ssq 2 m ≤ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; simp [ssq_zero]
    rw [ssq_step 2 m le_rfl h0]
    have := ih (m / 2) (Nat.div_lt_self h0 (by norm_num))
    have hr : m % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have : (m % 2) ^ 2 = m % 2 := by interval_cases (m % 2) <;> rfl
    omega

private lemma ssq2_lt (m : ℕ) (hm : 2 ≤ m) : Ssq 2 m < m := by
  rw [ssq_step 2 m le_rfl (by omega)]
  have := ssq2_le (m / 2)
  have hr : m % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have : (m % 2) ^ 2 = m % 2 := by interval_cases (m % 2) <;> rfl
  omega

private lemma ssq4_small : ∀ m < 16, Ssq 4 m ≤ m + 8 := by
  decide +kernel

private lemma ssq4_le : ∀ m, Ssq 4 m ≤ m + 8 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hm : m < 16
    · exact ssq4_small m hm
    rw [ssq_step 4 m (by norm_num) (by omega)]
    have := ih (m / 4) (Nat.div_lt_self (by omega) (by norm_num))
    have hr : m % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have : (m % 4) ^ 2 ≤ 9 := by interval_cases (m % 4) <;> norm_num
    omega

private lemma ssq4_lt (m : ℕ) (hm : 24 ≤ m) : Ssq 4 m < m := by
  rw [ssq_step 4 m (by norm_num) (by omega)]
  have := ssq4_le (m / 4)
  have hr : m % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have : (m % 4) ^ 2 ≤ 9 := by interval_cases (m % 4) <;> norm_num
  omega

private lemma small4 : ∀ m < 24, 1 ≤ m → ∃ t, t < 8 ∧ (Ssq 4)^[t] m = 1 := by
  decide +kernel

private lemma reach (b : ℕ) (hb : 2 ≤ b) (B : ℕ)
    (hlt : ∀ m, B ≤ m → Ssq b m < m)
    (hsmall : ∀ m < B, 1 ≤ m → ∃ t, (Ssq b)^[t] m = 1) :
    ∀ m, 1 ≤ m → ∃ t, (Ssq b)^[t] m = 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    by_cases h : m < B
    · exact hsmall m h hm
    obtain ⟨t, ht⟩ := ih (Ssq b m) (hlt m (by omega)) (ssq_pos b hb m hm)
    exact ⟨t + 1, by rw [Function.iterate_succ_apply]; exact ht⟩

theorem OMA.solution : OMA.R_oeis_a336744_R1.H1 := by
  rintro b (rfl | rfl)
  · refine ⟨by decide +kernel, reach 2 le_rfl 2 ssq2_lt ?_⟩
    intro m hm h1
    exact ⟨0, by simp; omega⟩
  · refine ⟨by decide +kernel, reach 4 (by norm_num) 24 ssq4_lt ?_⟩
    intro m hm h1
    obtain ⟨t, -, ht⟩ := small4 m hm h1
    exact ⟨t, ht⟩
