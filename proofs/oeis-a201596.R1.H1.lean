import OMAReductions.R_oeis_a201596_R1

lemma natlog_le (p : ℕ) : (Nat.log 3 p : ℝ) ≤ Real.log p / Real.log 3 := by
  have := Real.natLog_le_logb p 3
  simpa [Real.logb] using this

open OMA.S_oeis_a201596 in
theorem OMA.solution : OMA.R_oeis_a201596_R1.H1 := by
  unfold OMA.R_oeis_a201596_R1.H1
  rintro ⟨C, h⟩
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨C / Real.log 3 ^ 4, ?_⟩
  intro p q hp hq hpq hr
  have h1 := h p q hp hq hpq hr
  have e : (q : ℝ) - p = ((q - p : ℕ) : ℝ) := by push_cast [hpq.le]; ring
  rw [e]
  have h2 : ((q - p : ℕ) : ℝ) ≤ (C : ℝ) * (Nat.log 3 p : ℝ) ^ 4 := by exact_mod_cast h1
  have h4 : (Nat.log 3 p : ℝ) ^ 4 ≤ (Real.log p / Real.log 3) ^ 4 :=
    pow_le_pow_left₀ (by positivity) (natlog_le p) 4
  calc ((q - p : ℕ) : ℝ) ≤ (C : ℝ) * (Nat.log 3 p : ℝ) ^ 4 := h2
    _ ≤ (C : ℝ) * (Real.log p / Real.log 3) ^ 4 := by gcongr
    _ = C / Real.log 3 ^ 4 * Real.log p ^ 4 := by rw [div_pow]; ring
