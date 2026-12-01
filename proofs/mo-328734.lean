import OMAStatements.S_mo_328734
import Mathlib

namespace X328734
open Polynomial Filter Topology OMA.S_mo_328734

noncomputable def bump : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

noncomputable def ψ : ℝ → ℝ := fun t => bump t

lemma ψ_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ := bump.contDiff

lemma ψ_zero : ψ 0 = 1 := bump.one_of_mem_closedBall (by norm_num [bump])

lemma ψ_vanish (t : ℝ) (h : 1 / 2 ≤ |t|) : ψ t = 0 :=
  bump.zero_of_le_dist (by simpa [bump, Real.dist_eq] using h)

noncomputable def V : ℝ × ℝ → ℝ × ℝ := fun _ => ((1 : ℝ), (0 : ℝ))

noncomputable def G (k : ℕ) (P : ℝ[X]) : ℝ × ℝ → ℝ := fun q => ψ (q.2 - 2 * k) * P.eval q.1

lemma G_smooth (k : ℕ) (P : ℝ[X]) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (G k P) := by
  have hP : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : ℝ => P.eval x) := by
    simpa [Polynomial.coe_aeval_eq_eval] using Polynomial.contDiff_aeval (𝕜 := ℝ) P _
  exact (ψ_smooth.comp (contDiff_snd.sub contDiff_const)).mul (hP.comp contDiff_fst)

lemma lieD_G (k : ℕ) (P : ℝ[X]) : lieD V (G k P) = G k (derivative P) := by
  funext q
  have hψ : HasDerivAt ψ (deriv ψ (q.2 - 2 * k)) (q.2 - 2 * k) :=
    ((ψ_smooth.differentiable (by simp)) _).hasDerivAt
  have ha : HasFDerivAt (fun q : ℝ × ℝ => ψ (q.2 - 2 * k))
      (deriv ψ (q.2 - 2 * k) • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    hψ.comp_hasFDerivAt q ((hasFDerivAt_snd).sub_const _)
  have hb : HasFDerivAt (fun q : ℝ × ℝ => P.eval q.1)
      ((derivative P).eval q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
    (Polynomial.hasDerivAt P q.1).comp_hasFDerivAt q hasFDerivAt_fst
  have hG : HasFDerivAt (fun q : ℝ × ℝ => ψ (q.2 - 2 * k) * P.eval q.1)
      (ψ (q.2 - 2 * k) • (derivative P).eval q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        P.eval q.1 • deriv ψ (q.2 - 2 * k) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := ha.mul hb
  unfold lieD
  rw [show G k P = fun q : ℝ × ℝ => ψ (q.2 - 2 * k) * P.eval q.1 from rfl, hG.fderiv]
  simp [V, G]

lemma iter_G (k n : ℕ) (P : ℝ[X]) : (lieD V)^[n] (G k P) = G k (derivative^[n] P) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, lieD_G, Function.iterate_succ_apply']

lemma lieD_congr {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : f =ᶠ[𝓝 p] g) :
    lieD V f =ᶠ[𝓝 p] lieD V g := by
  filter_upwards [h.eventuallyEq_nhds] with q hq
  simp [lieD, hq.fderiv_eq]

lemma iter_congr {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : f =ᶠ[𝓝 p] g) (n : ℕ) :
    (lieD V)^[n] f =ᶠ[𝓝 p] (lieD V)^[n] g := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact lieD_congr ih

noncomputable def s : ℝ × ℝ → ℝ := fun q => ∑' j : ℕ, G j (X ^ j) q

noncomputable def kk (p : ℝ × ℝ) : ℕ := (⌊(p.2 + 1) / 2⌋).toNat

lemma far (p : ℝ × ℝ) (j : ℕ) (hj : j ≠ kk p) : 1 ≤ |p.2 - 2 * j| := by
  set m := ⌊(p.2 + 1) / 2⌋ with hm
  have h1 := Int.floor_le ((p.2 + 1) / 2)
  have h2 := Int.lt_floor_add_one ((p.2 + 1) / 2)
  rw [← hm] at h1 h2
  have hk : kk p = m.toNat := rfl
  rcases le_or_gt ((j : ℤ)) m with hjm | hjm
  · have : (j : ℤ) ≤ m - 1 := by
      have : (j : ℤ) ≠ m := by
        intro e; apply hj; rw [hk, ← e]; simp
      omega
    have : (j : ℝ) ≤ (m : ℝ) - 1 := by exact_mod_cast this
    rw [abs_of_nonneg (by linarith)]; linarith
  · have : (m : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hjm
    rw [abs_of_nonpos (by linarith)]; linarith

lemma s_local (p : ℝ × ℝ) : s =ᶠ[𝓝 p] G (kk p) (X ^ kk p) := by
  filter_upwards [Metric.ball_mem_nhds p (by norm_num : (0 : ℝ) < 1 / 2)] with q hq
  have hq2 : |q.2 - p.2| < 1 / 2 := by
    rw [Metric.mem_ball, Prod.dist_eq] at hq
    have := lt_of_le_of_lt (le_max_right _ _) hq
    rwa [Real.dist_eq] at this
  unfold s
  refine tsum_eq_single (kk p) (fun j hj => ?_)
  have h1 := far p j hj
  have : 1 / 2 ≤ |q.2 - 2 * j| := by
    have := abs_sub_abs_le_abs_sub (p.2 - 2 * j) (q.2 - 2 * j)
    rw [show p.2 - 2 * j - (q.2 - 2 * j) = -(q.2 - p.2) by ring, abs_neg] at this
    linarith
  simp [G, ψ_vanish _ this]

lemma s_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) s := by
  rw [contDiff_iff_contDiffAt]
  intro p
  exact (G_smooth (kk p) _).contDiffAt.congr_of_eventuallyEq (s_local p)

lemma iter_s (p : ℝ × ℝ) (n : ℕ) :
    (lieD V)^[n] s p = G (kk p) (derivative^[n] (X ^ kk p)) p := by
  rw [(iter_congr (s_local p) n).eq_of_nhds, iter_G]

end X328734

open X328734 OMA.S_mo_328734 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_328734.main) := by
  intro h
  obtain ⟨K, hK⟩ := h (ℝ × ℝ) X328734.V X328734.s contDiff_const s_smooth (fun p => ⟨kk p + 1, by
    rw [iter_s, Polynomial.iterate_derivative_X_pow_eq_smul,
      Nat.descFactorial_of_lt (Nat.lt_succ_self _)]
    simp [G]⟩)
  have hk : kk ((1 : ℝ), (2 * K : ℝ)) = K := by
    unfold kk
    have : ⌊((2 * K : ℝ) + 1) / 2⌋ = (K : ℤ) := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    simp only
    rw [this]; simp
  have := hK ((1 : ℝ), (2 * K : ℝ))
  rw [iter_s, hk, Polynomial.iterate_derivative_X_pow_eq_smul, Nat.descFactorial_self] at this
  simp [G, ψ_zero, Nat.factorial_ne_zero] at this
