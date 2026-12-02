import OMAStatements.S_mo_424659
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_424659.main := by
  intro N hN S a γ p q hγ h1 h2 h3 h4 h5 r hr0 hr F D
  have hq : q < S := lt_of_lt_of_le h5 (min_le_right _ _)
  have hS2 : 2 < S := by linarith
  have ha : 1 < a := by show 1 < S / 2; linarith
  have ha0 : 0 < a := by linarith
  have ha1 : a - 1 ≠ 0 := by linarith
  have hF : F * (a - 1) = a * (q - 2) := by
    show a * (q - 2) / (a - 1) * (a - 1) = a * (q - 2); field_simp
  have hD : 0 < D := by
    show 0 < S - a * (q - 2) / (a - 1)
    have hae : a = S / 2 := rfl
    rw [sub_pos, div_lt_iff₀ (by linarith), hae]
    nlinarith
  have hDne : D ≠ 0 := hD.ne'
  have hrk : ∀ k, r k = F + a ^ k * D := by
    intro k
    induction k with
    | zero => rw [hr0]; show S = F + a ^ 0 * (S - F); ring
    | succ k ih =>
      rw [hr, ih, pow_succ]
      linear_combination hF
  have hgeo : ∀ k : ℕ, (∑ i ∈ Finset.range k, a ^ (i + 1)) = a * (a ^ k - 1) / (a - 1) := by
    intro k
    rw [eq_div_iff ha1]
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, add_mul, ih]; ring
  have hu : Tendsto (fun k : ℕ => (a⁻¹) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ ha)
  have hden : Tendsto (fun k : ℕ => F * (a⁻¹) ^ k + D) atTop (𝓝 D) := by
    simpa using (tendsto_const_nhds (x := F)).mul hu |>.add (tendsto_const_nhds (x := D))
  have hpk : ∀ k : ℕ, a ^ k ≠ 0 := fun k => pow_ne_zero _ ha0.ne'
  have hsplit : ∀ k : ℕ, a ^ k * (a⁻¹) ^ k = 1 := by
    intro k; rw [← mul_pow, mul_inv_cancel₀ ha0.ne', one_pow]
  have hrk' : ∀ k : ℕ, r k = a ^ k * (F * (a⁻¹) ^ k + D) := by
    intro k; rw [hrk k, mul_add, ← mul_assoc, mul_comm (a ^ k) F, mul_assoc, hsplit, mul_one]
  have hpos : ∀ k : ℕ, F * (a⁻¹) ^ k + D ≠ 0 := by
    intro k h; have := hrk' k; rw [h, mul_zero] at this
    have h0 : 0 < r k := by
      rw [hrk k]
      have : 0 ≤ F := by
        have : 0 ≤ F * (a - 1) := by rw [hF]; nlinarith
        exact nonneg_of_mul_nonneg_left this (by linarith)
      positivity
    linarith
  refine ⟨hD, hgeo, ?_, ?_⟩
  · have hfun : (fun k : ℕ => (∑ i ∈ Finset.range k, a ^ (i + 1)) / r k) =
        fun k : ℕ => a / (a - 1) * (1 - (a⁻¹) ^ k) / (F * (a⁻¹) ^ k + D) := by
      funext k
      have h1 := hsplit k
      have h2 := hpk k
      have h3 := hpos k
      rw [hgeo, hrk' k, show a * (a ^ k - 1) = a * (a ^ k * (1 - (a⁻¹) ^ k)) by rw [mul_sub (a ^ k), mul_one, h1]]
      field_simp
    rw [hfun]
    have := ((tendsto_const_nhds (x := a / (a - 1))).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hu)).div hden hDne
    have e : a / ((a - 1) * D) = a / (a - 1) * (1 - 0) / D := by simp only [sub_zero, mul_one]; exact (div_div _ _ _).symm
    rw [e]; exact this
  · have hfun : (fun k : ℕ => a ^ k * r 0 / r k) = fun k : ℕ => S / (F * (a⁻¹) ^ k + D) := by
      funext k
      rw [hrk' k, hr0, mul_div_mul_left _ _ (hpk k)]
    rw [hfun]
    exact (tendsto_const_nhds (x := S)).div hden hDne
