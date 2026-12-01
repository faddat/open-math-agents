import OMAStatements.S_mo_349777
import Mathlib

/-!
Counterexample on `X = ℂ`: `K = 0` and `K_n(z, w) = exp((n+1)(z - w̄)^2)/(n+1)`.  Each `K_n` is
holomorphic in `z`, antiholomorphic in `w` and Hermitean, since `(w - z̄)^2 = conj((z - w̄)^2)`.
On the diagonal `(z - z̄)^2 = -4 (Im z)^2 ≤ 0`, so `|K_n(z,z)| ≤ 1/(n+1) → 0` uniformly.  But at
the point `(1, 0)` we get `K_n = e^(n+1)/(n+1) ≥ 1`, so there is no convergence off the diagonal.
-/

namespace OMA.S_mo_349777.Proof

open OMA.S_mo_349777

noncomputable def Kn (n : ℕ) (p : (Fin 1 → ℂ) × (Fin 1 → ℂ)) : ℂ :=
  Complex.exp (((n : ℂ) + 1) * (p.1 0 - (starRingEnd ℂ) (p.2 0)) ^ 2) / ((n : ℂ) + 1)

theorem Kn_conj (n : ℕ) (z w : Fin 1 → ℂ) :
    (starRingEnd ℂ) (Kn n (z, w)) =
      Complex.exp (((n : ℂ) + 1) * ((starRingEnd ℂ) (z 0) - w 0) ^ 2) / ((n : ℂ) + 1) := by
  unfold Kn
  rw [map_div₀, ← Complex.exp_conj]
  simp only [map_mul, map_pow, map_sub, map_add, map_natCast, map_one, Complex.conj_conj]

theorem herm (n : ℕ) : HermitianSesqui Set.univ (Kn n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro w _
    apply Differentiable.differentiableOn
    show Differentiable ℂ (fun z : Fin 1 → ℂ =>
      Complex.exp (((n : ℂ) + 1) * (z 0 - (starRingEnd ℂ) (w 0)) ^ 2) / ((n : ℂ) + 1))
    fun_prop
  · intro z _
    simp only [Kn_conj]
    apply Differentiable.differentiableOn
    fun_prop
  · intro z _ w _
    rw [Kn_conj]
    unfold Kn
    congr 3
    ring

theorem herm0 : HermitianSesqui (Set.univ : Set (Fin 1 → ℂ)) (fun _ => 0) := by
  refine ⟨fun _ _ => differentiableOn_const _, fun _ _ => ?_, fun _ _ _ _ => by simp⟩
  simp only [map_zero]
  exact differentiableOn_const _

theorem diag_bound (n : ℕ) (z : Fin 1 → ℂ) : ‖Kn n (z, z)‖ ≤ 1 / ((n : ℝ) + 1) := by
  unfold Kn
  simp only
  have e : (z 0 - (starRingEnd ℂ) (z 0)) ^ 2 = ((-4 * (z 0).im ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [pow_two] <;> ring
  rw [e, norm_div, Complex.norm_exp]
  have hre : (((n : ℂ) + 1) * ((-4 * (z 0).im ^ 2 : ℝ) : ℂ)).re = ((n : ℝ) + 1) * (-4 * (z 0).im ^ 2) := by
    rw [show (((n : ℂ) + 1) * ((-4 * (z 0).im ^ 2 : ℝ) : ℂ))
        = ((((n : ℝ) + 1) * (-4 * (z 0).im ^ 2) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  rw [hre]
  have hn : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
    rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [hn]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Real.exp_le_one_iff]
  have : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  nlinarith [sq_nonneg (z 0).im]

end OMA.S_mo_349777.Proof

open OMA.S_mo_349777 OMA.S_mo_349777.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_349777.main := by
  intro h
  have hconn : IsConnected (Set.univ : Set (Fin 1 → ℂ)) := isConnected_univ
  let p : (Fin 1 → ℂ) × (Fin 1 → ℂ) := (fun _ => 1, fun _ => 0)
  have hU := h 1 Set.univ isOpen_univ hconn Kn (fun _ => 0) herm herm0 ?_ {p}
    isCompact_singleton (by simp)
  · have ht := hU.tendsto_at (Set.mem_singleton p)
    have hn := (continuous_norm.tendsto _).comp ht
    simp only [norm_zero] at hn
    have hge : ∀ n : ℕ, 1 ≤ ‖Kn n p‖ := by
      intro n
      unfold Kn
      simp only [p, map_zero, sub_zero, one_pow, mul_one]
      have e : Complex.exp ((n : ℂ) + 1) / ((n : ℂ) + 1)
          = ((Real.exp ((n : ℝ) + 1) / ((n : ℝ) + 1) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      rw [le_div_iff₀ (by positivity), one_mul]
      have := Real.add_one_le_exp ((n : ℝ) + 1)
      linarith
    have hlim := ge_of_tendsto hn (Filter.Eventually.of_forall hge)
    norm_num at hlim
  · intro C _ _
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn z _ => ?_⟩
    rw [dist_zero_left]
    calc ‖Kn n (z, z)‖ ≤ 1 / ((n : ℝ) + 1) := diag_bound n z
      _ ≤ 1 / ((N : ℝ) + 1) := by
          apply one_div_le_one_div_of_le (by positivity)
          have : (N : ℝ) ≤ n := by exact_mod_cast hn
          linarith
      _ < ε := hN
