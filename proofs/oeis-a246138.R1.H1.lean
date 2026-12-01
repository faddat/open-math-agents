import OMAReductions.R_oeis_a246138_R1
import Mathlib

/-! Cauchy–d'Alembert: if `f (n+1) / f n → L > 0` and `f` is eventually positive, then
`f n ^ (1 / n) → L` (Cesàro on the log differences), hence the root ratios tend to `1`. -/

namespace A246138H1

open Filter Topology Finset

theorem log_div_n (f : ℕ → ℝ) (L : ℝ) (hL : 0 < L)
    (hr : Tendsto (fun n : ℕ => f (n + 1) / f n) atTop (𝓝 L)) (hp : ∀ᶠ n in atTop, 0 < f n) :
    Tendsto (fun n : ℕ => Real.log (f n) / n) atTop (𝓝 (Real.log L)) := by
  set c : ℕ → ℝ := fun n => Real.log (f n)
  have hd : Tendsto (fun n => c (n + 1) - c n) atTop (𝓝 (Real.log L)) := by
    have h1 : Tendsto (fun n => Real.log (f (n + 1) / f n)) atTop (𝓝 (Real.log L)) :=
      (Real.continuousAt_log hL.ne').tendsto.comp hr
    refine h1.congr' ?_
    have hp1 : ∀ᶠ n in atTop, 0 < f (n + 1) := (tendsto_add_atTop_nat 1).eventually hp
    filter_upwards [hp, hp1] with n h0 h1
    simp only [c]
    rw [Real.log_div h1.ne' h0.ne']
  have hc := hd.cesaro
  have hsum : ∀ n, (∑ i ∈ range n, (c (i + 1) - c i)) = c n - c 0 := fun n =>
    Finset.sum_range_sub c n
  simp only [hsum] at hc
  have h0 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * c 0) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (c 0)
  have := hc.add h0
  simp only [add_zero] at this
  refine this.congr' ?_
  filter_upwards with n
  simp only [c]
  field_simp
  ring

theorem root_tendsto (f : ℕ → ℝ) (L : ℝ) (hL : 0 < L)
    (hr : Tendsto (fun n : ℕ => f (n + 1) / f n) atTop (𝓝 L)) (hp : ∀ᶠ n in atTop, 0 < f n) :
    Tendsto (fun n : ℕ => f n ^ (1 / (n : ℝ))) atTop (𝓝 L) := by
  have h := (Real.continuous_exp.tendsto _).comp (log_div_n f L hL hr hp)
  rw [Function.comp_def, Real.exp_log hL] at h
  refine h.congr' ?_
  filter_upwards [hp] with n hn
  rw [Real.rpow_def_of_pos hn]
  congr 1
  ring

theorem bridge (f : ℕ → ℝ) (L : ℝ) (hL : 0 < L)
    (hr : Tendsto (fun n : ℕ => f (n + 1) / f n) atTop (𝓝 L)) (hp : ∀ᶠ n in atTop, 0 < f n) :
    Tendsto (fun n : ℕ => f (n + 1) ^ (1 / ((n : ℝ) + 1)) / f n ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
  have h0 := root_tendsto f L hL hr hp
  have h1 : Tendsto (fun n : ℕ => f (n + 1) ^ (1 / ((n : ℝ) + 1))) atTop (𝓝 L) := by
    have := (tendsto_add_atTop_iff_nat 1).mpr h0
    simpa [Nat.cast_add, Nat.cast_one] using this
  have := h1.div h0 hL.ne'
  rwa [div_self hL.ne'] at this

end A246138H1

theorem OMA.solution : OMA.R_oeis_a246138_R1.H1 := by
  intro hr hp
  exact A246138H1.bridge _ 9 (by norm_num) hr hp
