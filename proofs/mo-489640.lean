import OMAStatements.S_mo_489640
import Mathlib

namespace M489640
open Filter Topology

noncomputable def cc (n : ℕ) : ℝ := if Even n then 1 - 1 / ((n : ℝ) + 2) else 1 + 1 / ((n : ℝ) + 2)
noncomputable def φ (n : ℕ) (x : ℝ) : ℝ := 1 - Real.exp (-(n : ℝ) * x ^ 2)
noncomputable def F (n : ℕ) (p : ℝ × ℝ) : ℝ × ℝ := (-(cc n) * p.1, φ n p.1)

theorem φ_zero (n : ℕ) : φ n 0 = 0 := by simp [φ]

theorem φ_cont (n : ℕ) : Continuous (φ n) := by unfold φ; fun_prop

theorem iter (n : ℕ) (p : ℝ × ℝ) :
    ∀ k, (F n)^[k + 1] p = ((-(cc n)) ^ (k + 1) * p.1, φ n ((-(cc n)) ^ k * p.1)) := by
  intro k
  induction k with
  | zero => simp [F]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [F, Prod.mk.injEq]
    constructor
    · ring
    · first | rfl | (congr 1; ring) | simp [pow_succ]

theorem inv_small : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
  Tendsto.div_atTop tendsto_const_nhds
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

theorem cc_tendsto : Tendsto cc atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub inv_small
  have h2 : Tendsto (fun n : ℕ => 1 + 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add inv_small
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2 (fun n => ?_) (fun n => ?_)
  · have : 0 ≤ 1 / ((n : ℝ) + 2) := by positivity
    simp only [cc]; split_ifs <;> linarith
  · have : 0 ≤ 1 / ((n : ℝ) + 2) := by positivity
    simp only [cc]; split_ifs <;> linarith

theorem cc_pos (n : ℕ) : 0 < cc n := by
  have h : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num); linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have : 0 ≤ 1 / ((n : ℝ) + 2) := by positivity
  simp only [cc]; split_ifs <;> linarith

theorem cc_even (n : ℕ) : |-(cc (2 * n))| < 1 := by
  have h0 : 0 < 1 / (((2 * n : ℕ) : ℝ) + 2) := by positivity
  have hc : cc (2 * n) = 1 - 1 / (((2 * n : ℕ) : ℝ) + 2) := by
    simp [cc, even_two_mul]
  rw [abs_neg, abs_of_pos (cc_pos _), hc]; linarith

theorem cc_odd (n : ℕ) : 1 ≤ cc (2 * n + 1) := by
  have h0 : 0 < 1 / (((2 * n + 1 : ℕ) : ℝ) + 2) := by positivity
  have hc : cc (2 * n + 1) = 1 + 1 / (((2 * n + 1 : ℕ) : ℝ) + 2) := by
    simp only [cc, if_neg (Nat.not_even_iff_odd.2 (odd_two_mul_add_one n))]
  rw [hc]; linarith

end M489640

open M489640 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_489640.main := by
  refine ⟨F, fun n => ?_, fun p => ?_, ?_, fun p => ?_, fun n p => ?_, fun n => ?_, fun n => ?_⟩
  · unfold F φ; fun_prop
  · show Tendsto (fun n => F n p) atTop (𝓝 (-p.1, if p.1 = 0 then 0 else 1))
    refine Tendsto.prodMk_nhds ?_ ?_
    · simpa using (cc_tendsto.neg.mul_const p.1)
    · split_ifs with hp
      · simp only [F, hp, φ_zero]; exact tendsto_const_nhds
      · have hpos : 0 < p.1 ^ 2 := by positivity
        have h1 : Tendsto (fun n : ℕ => -(n : ℝ) * p.1 ^ 2) atTop atBot := by
          have := tendsto_natCast_atTop_atTop.atTop_mul_const hpos
          exact (tendsto_neg_atTop_atBot.comp this).congr fun n => by simp [neg_mul]
        have h2 := (Real.tendsto_exp_atBot.comp h1)
        simpa [F, φ] using (tendsto_const_nhds (x := (1:ℝ))).sub h2
  · intro h
    have hp : Tendsto (fun k : ℕ => ((1:ℝ) / ((k : ℝ) + 1), (0:ℝ))) atTop (𝓝 0) := by
      rw [← Prod.mk_zero_zero]
      exact tendsto_one_div_add_atTop_nhds_zero_nat.prodMk_nhds tendsto_const_nhds
    have h2 := (continuous_snd.tendsto _).comp (h.tendsto.comp hp)
    have h3 : (fun k : ℕ => (OMA.S_mo_489640.limitMap ((1:ℝ) / ((k : ℝ) + 1), (0:ℝ))).2) =
        fun _ => (1:ℝ) := by
      funext k
      have : (1:ℝ) / ((k : ℝ) + 1) ≠ 0 := by positivity
      have hk : (k : ℝ) + 1 ≠ 0 := by positivity
      simp [OMA.S_mo_489640.limitMap, this, hk]
    have h4 : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 (OMA.S_mo_489640.limitMap 0).2) := by
      rw [← h3]; exact h2
    have := tendsto_nhds_unique tendsto_const_nhds h4
    simp [OMA.S_mo_489640.limitMap] at this
  · constructor
    · intro h
      simp only [OMA.S_mo_489640.limitMap, Prod.ext_iff] at h
      have h1 : p.1 = 0 := by linarith [h.1]
      rw [h1] at h
      ext
      · exact h1
      · simpa using h.2.symm
    · rintro rfl; simp [OMA.S_mo_489640.limitMap]
  · constructor
    · intro h
      simp only [F, Prod.ext_iff] at h
      have hc := cc_pos n
      have h1 : p.1 = 0 := by nlinarith [h.1]
      ext
      · exact h1
      · rw [← h.2, h1, φ_zero]; rfl
    · rintro rfl; simp [F, φ_zero]
  · ext p
    simp only [OMA.S_mo_489640.stable, Set.mem_setOf_eq, Set.mem_univ, iff_true]
    rw [← tendsto_add_atTop_iff_nat 1]
    simp only [iter]
    have hpow := tendsto_pow_atTop_nhds_zero_of_abs_lt_one (cc_even n)
    rw [← Prod.mk_zero_zero]
    refine Tendsto.prodMk_nhds ?_ ?_
    · simpa using ((hpow.comp (tendsto_add_atTop_nat 1)).mul_const p.1)
    · have hpm : Tendsto (fun k : ℕ => (-cc (2 * n)) ^ k * p.1) atTop (𝓝 0) := by
        simpa using hpow.mul_const p.1
      have := ((φ_cont (2 * n)).tendsto 0).comp hpm
      rw [φ_zero] at this
      exact this
  · ext p
    simp only [OMA.S_mo_489640.stable, Set.mem_setOf_eq]
    rw [← tendsto_add_atTop_iff_nat 1]
    simp only [iter]
    constructor
    · intro h
      by_contra hp
      have h1 := (continuous_fst.tendsto _).comp h
      simp only [Function.comp_def, Prod.fst_zero] at h1
      have hpos : 0 < |p.1| := abs_pos.2 hp
      obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.1 h1 |p.1| hpos)
      have := hk k le_rfl
      rw [Real.dist_eq, sub_zero, abs_mul, abs_pow, abs_neg, abs_of_pos (cc_pos _)] at this
      have h2 : 1 ≤ cc (2 * n + 1) ^ (k + 1) := one_le_pow₀ (cc_odd n)
      nlinarith
    · intro hp
      simp only [hp, mul_zero, φ_zero]
      exact tendsto_const_nhds
