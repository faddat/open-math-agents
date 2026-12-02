import OMAStatements.S_mo_366441
import Mathlib

namespace OMA.P66441

open MeasureTheory Set Filter Topology

def lev (k : ℕ) : ℕ := Nat.log 2 (k + 1)
def pos (k : ℕ) : ℕ := k + 1 - 2 ^ lev k

/-- The typewriter sets. -/
def A (k : ℕ) : Set ℝ := Ico ((pos k : ℝ) / 2 ^ lev k) (((pos k : ℝ) + 1) / 2 ^ lev k)

theorem lev_pos (j i : ℕ) (hi : i < 2 ^ j) :
    lev (2 ^ j + i - 1) = j ∧ pos (2 ^ j + i - 1) = i := by
  have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have e : 2 ^ j + i - 1 + 1 = 2 ^ j + i := by omega
  have hl : lev (2 ^ j + i - 1) = j := by
    unfold lev
    rw [e, Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩)]
    constructor
    · omega
    · rw [pow_succ]; omega
  refine ⟨hl, ?_⟩
  unfold pos
  rw [hl, e]; omega

theorem vol_A (k : ℕ) : volume (A k) ≤ ENNReal.ofReal (2 / ((k : ℝ) + 1)) := by
  unfold A
  rw [Real.volume_Ico]
  apply ENNReal.ofReal_le_ofReal
  have h2 : (0 : ℝ) < 2 ^ lev k := by positivity
  have hlt : k + 1 < 2 ^ (lev k + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hlt' : ((k : ℝ) + 1) < 2 * 2 ^ lev k := by
    have : ((k + 1 : ℕ) : ℝ) < ((2 ^ (lev k + 1) : ℕ) : ℝ) := by exact_mod_cast hlt
    push_cast at this; rw [pow_succ] at this; linarith
  rw [show ((pos k : ℝ) + 1) / 2 ^ lev k - (pos k : ℝ) / 2 ^ lev k = 1 / 2 ^ lev k by ring]
  rw [div_le_div_iff₀ h2 (by positivity)]
  linarith

theorem mem_A_iff (j i : ℕ) (hi : i < 2 ^ j) (ω : ℝ) (hω : 0 ≤ ω) :
    ω ∈ A (2 ^ j + i - 1) ↔ ⌊ω * 2 ^ j⌋₊ = i := by
  obtain ⟨hl, hp⟩ := lev_pos j i hi
  unfold A
  rw [hl, hp, mem_Ico, Nat.floor_eq_iff (by positivity)]
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  rw [div_le_iff₀ h2, lt_div_iff₀ h2]

theorem freq (ω : ℝ) (hω : ω ∈ Ico (0 : ℝ) 1) (b : Bool) :
    ∃ᶠ k in atTop, (ω ∈ A k ↔ b = true) := by
  rw [Nat.frequently_atTop_iff_infinite]
  apply Set.infinite_of_forall_exists_gt
  intro K
  set j := K + 1 with hj
  have hjK : K < 2 ^ j - 1 := by
    have : j < 2 ^ j := Nat.lt_two_pow_self
    omega
  set i := ⌊ω * 2 ^ j⌋₊ with hi
  have hi2 : i < 2 ^ j := by
    rw [hi, Nat.floor_lt (by positivity [hω.1])]
    have : ω * 2 ^ j < 1 * 2 ^ j := mul_lt_mul_of_pos_right hω.2 (by positivity)
    push_cast; linarith
  cases b with
  | true =>
    refine ⟨2 ^ j + i - 1, ?_, by omega⟩
    show ω ∈ A (2 ^ j + i - 1) ↔ true = true
    simp only [iff_true]
    rw [mem_A_iff j i hi2 ω hω.1]
  | false =>
    set i' := if i = 0 then 1 else 0 with hi'
    have hi'2 : i' < 2 ^ j := by
      have : 2 ≤ 2 ^ j := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [hi']; split_ifs <;> omega
    refine ⟨2 ^ j + i' - 1, ?_, by omega⟩
    show ω ∈ A (2 ^ j + i' - 1) ↔ false = true
    simp only [Bool.false_eq_true, iff_false]
    rw [mem_A_iff j i' hi'2 ω hω.1, ← hi]
    rw [hi']; split_ifs <;> omega

end OMA.P66441

open MeasureTheory Set Filter Topology OMA.P66441 in
theorem OMA.solution : type_of% @OMA.S_mo_366441.main := by
  intro p _ hp
  classical
  set μ : Measure ℝ := volume.restrict (Ico (0 : ℝ) 1) with hμ
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 (by simp)
  have hp0 : p ≠ 0 := by
    have : (1 : ENNReal) ≤ p := Fact.out
    intro h; rw [h] at this; simp at this
  let S : ℝ → Set ℝ := fun u => if ∃ k : ℕ, u = 1 / ((k : ℝ) + 1) then A (⌊u⁻¹⌋₊ - 1) else ∅
  have hS : ∀ u, MeasurableSet (S u) := by
    intro u; simp only [S]; split_ifs
    · exact measurableSet_Ico
    · exact MeasurableSet.empty
  have hμS : ∀ u, μ (S u) ≠ ⊤ := fun u => measure_ne_top μ _
  let f : ℝ → Lp ℝ p μ := fun u => indicatorConstLp p (hS u) (hμS u) u
  have hnorm : ∀ u, ‖f u‖ = |u| * μ.real (S u) ^ (1 / p.toReal) := by
    intro u
    simp only [f]
    rw [norm_indicatorConstLp hp0 hp, Real.norm_eq_abs]
  have hSk : ∀ k : ℕ, S (1 / ((k : ℝ) + 1)) = A k := by
    intro k
    simp only [S]
    rw [if_pos ⟨k, rfl⟩, one_div, inv_inv]
    congr 1
    rw [show ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
    omega
  have hmeas : ∀ u, μ.real (S u) ≤ 2 * |u| := by
    intro u
    by_cases h : ∃ k : ℕ, u = 1 / ((k : ℝ) + 1)
    · obtain ⟨k, rfl⟩ := h
      rw [hSk k]
      have h1 : μ (A k) ≤ ENNReal.ofReal (2 / ((k : ℝ) + 1)) :=
        (Measure.restrict_apply_le _ _).trans (vol_A k)
      have h2 : μ.real (A k) ≤ 2 / ((k : ℝ) + 1) := by
        rw [measureReal_def]
        exact ENNReal.toReal_le_of_le_ofReal (by positivity) h1
      rw [abs_of_pos (by positivity)]
      calc μ.real (A k) ≤ 2 / ((k : ℝ) + 1) := h2
        _ = 2 * (1 / ((k : ℝ) + 1)) := by ring
    · simp only [S, if_neg h, measureReal_empty]
      exact mul_nonneg (by norm_num) (abs_nonneg u)
  have hpt : 0 < 1 / p.toReal := by
    have : (1 : ENNReal) ≤ p := Fact.out
    have : 1 ≤ p.toReal := by
      rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono hp this
    positivity
  have hf0 : f 0 = 0 := by
    rw [← norm_eq_zero, hnorm]; simp
  refine ⟨f, ?_, ?_⟩
  · rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, hf0, sub_zero, ContinuousLinearMap.zero_apply]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have ht : Tendsto (fun h : ℝ => (2 * |h|) ^ (1 / p.toReal)) (𝓝 0) (𝓝 0) := by
      have hcont : Continuous (fun h : ℝ => (2 * |h|) ^ (1 / p.toReal)) :=
        (continuous_const.mul continuous_abs).rpow_const (fun _ => Or.inr hpt.le)
      have := hcont.tendsto (0 : ℝ)
      rwa [abs_zero, mul_zero, Real.zero_rpow hpt.ne'] at this
    filter_upwards [(tendsto_order.1 ht).2 c hc] with h hh
    rw [hnorm, Real.norm_eq_abs]
    have hb : μ.real (S h) ^ (1 / p.toReal) ≤ (2 * |h|) ^ (1 / p.toReal) :=
      Real.rpow_le_rpow measureReal_nonneg (hmeas h) hpt.le
    calc |h| * μ.real (S h) ^ (1 / p.toReal) ≤ |h| * (2 * |h|) ^ (1 / p.toReal) :=
          mul_le_mul_of_nonneg_left hb (abs_nonneg h)
      _ ≤ |h| * c := mul_le_mul_of_nonneg_left hh.le (abs_nonneg h)
      _ = c * |h| := by ring
  · intro g hg
    have h1 : ∀ᵐ ω ∂μ, ∀ k : ℕ, g (1 / ((k : ℝ) + 1)) ω = (A k).indicator
        (fun _ => 1 / ((k : ℝ) + 1)) ω := by
      rw [ae_all_iff]
      intro k
      filter_upwards [hg (1 / ((k : ℝ) + 1)), indicatorConstLp_coeFn (p := p) (μ := μ)
        (hs := hS (1 / ((k : ℝ) + 1))) (hμs := hμS _) (c := 1 / ((k : ℝ) + 1))] with ω h1 h2
      rw [h1]
      simp only [f] at h2 ⊢
      rw [h2, hSk k]
    have h0 : ∀ᵐ ω ∂μ, g 0 ω = 0 := by
      filter_upwards [hg 0, indicatorConstLp_coeFn (p := p) (μ := μ) (hs := hS 0)
        (hμs := hμS 0) (c := (0 : ℝ))] with ω h1 h2
      rw [h1]; simp only [f] at h2 ⊢; rw [h2]; simp
    filter_upwards [h1, h0, ae_restrict_mem measurableSet_Ico] with ω h1 h0 hω
    intro hdiff
    set D := deriv (fun u => g u ω) 0 with hDdef
    have hslope := hdiff.hasDerivAt.tendsto_slope_zero_right
    have hu : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Eventually.of_forall fun k => by simp only [mem_Ioi]; positivity⟩
    have hlim := hslope.comp hu
    have hval : ∀ k : ℕ, ((fun t => t⁻¹ • ((fun u => g u ω) (0 + t) - (fun u => g u ω) 0)) ∘
        (fun k : ℕ => 1 / ((k : ℝ) + 1))) k = (A k).indicator (fun _ => (1 : ℝ)) ω := by
      intro k
      simp only [Function.comp_apply, zero_add, h0, sub_zero, smul_eq_mul, h1 k]
      simp only [indicator]
      split_ifs
      · field_simp
      · simp
    simp only [funext hval] at hlim
    have key : ∀ b : Bool, D = if b then 1 else 0 := by
      intro b
      obtain ⟨φ, hφ, hP⟩ := extraction_of_frequently_atTop (freq ω hω b)
      have hsub := hlim.comp hφ.tendsto_atTop
      have hconst : ((fun k => (A k).indicator (fun _ => (1 : ℝ)) ω) ∘ φ) =
          fun _ => if b then 1 else 0 := by
        funext n
        simp only [Function.comp_apply, indicator]
        have := hP n
        cases b <;> simp_all
      rw [hconst] at hsub
      exact tendsto_nhds_unique hsub tendsto_const_nhds
    have := (key true).symm.trans (key false)
    norm_num at this
