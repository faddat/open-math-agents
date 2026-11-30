import OMAStatements.S_mo_69419
import Mathlib

-- A Toeplitz operator T on l2 with T e_j = (a |i - j|)_i. If T is compact, the images of the
-- unit vectors (scaled into a ball mapped into a compact set) have a convergent subsequence
-- T(c e_(phi m)) -> y. The coordinate phi m + k of T(c e_(phi m)) is c a(k), while the
-- coordinates of y tend to 0, so c |a k| <= |T(c e_(phi m)) - y| + |y (phi m + k)| -> 0.
-- If a = 0 then T vanishes on every unit vector and hence T = 0. For the second part, a = 1 at 0
-- and 0 elsewhere is square summable and gives the identity, which is not compact.

open Filter Topology

namespace OMA.P_mo_69419

abbrev L2 := lp (fun _ : ℕ => ℝ) 2

theorem coord_tendsto (y : L2) : Tendsto (fun i => ‖y i‖) atTop (𝓝 0) := by
  have hm := (lp.memℓp y).summable (by norm_num)
  have h2 := hm.tendsto_atTop_zero
  have := h2.rpow_const (p := (1 / (2 : ENNReal).toReal)) (Or.inr (by norm_num))
  rw [Real.zero_rpow (by norm_num)] at this
  refine this.congr (fun i => ?_)
  rw [← Real.rpow_mul (norm_nonneg _)]
  norm_num

theorem fwd (a : ℕ → ℝ) (T : L2 →L[ℝ] L2)
    (hT : ∀ i j : ℕ, T (lp.single 2 j 1) i = a (Int.natAbs ((i : ℤ) - (j : ℤ))))
    (hc : IsCompactOperator T) (k : ℕ) : a k = 0 := by
  obtain ⟨K, hK, hKn⟩ := hc
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hKn
  set c : ℝ := ε / 2 with hc
  have hc0 : 0 < c := by positivity
  let x : ℕ → L2 := fun j => T (c • lp.single 2 j (1 : ℝ))
  have hxK : ∀ j, x j ∈ K := by
    intro j
    apply hball
    rw [Metric.mem_ball, dist_zero_right, norm_smul, lp.norm_single (by norm_num)]
    simp only [norm_one, Real.norm_eq_abs, abs_of_pos hc0, mul_one]
    linarith
  have hxi : ∀ j, x j (j + k) = c * a k := by
    intro j
    simp only [x, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hT]
    congr 2
    omega
  obtain ⟨y, -, φ, hφ, hlim⟩ := hK.tendsto_subseq hxK
  have hf : Tendsto (fun m => ‖x (φ m) - y‖) atTop (𝓝 0) := by
    have := (tendsto_iff_norm_sub_tendsto_zero.mp hlim)
    exact this
  have hg : Tendsto (fun m => ‖y (φ m + k)‖) atTop (𝓝 0) :=
    (coord_tendsto y).comp (tendsto_atTop_mono (fun m => Nat.le_add_right _ _) hφ.tendsto_atTop)
  have hle : ∀ m, |c * a k| ≤ ‖x (φ m) - y‖ + ‖y (φ m + k)‖ := by
    intro m
    have h1 := lp.norm_apply_le_norm (by norm_num : (2:ENNReal) ≠ 0) (x (φ m) - y) (φ m + k)
    rw [lp.coeFn_sub, Pi.sub_apply, hxi] at h1
    have h2 : |c * a k| ≤ ‖c * a k - y (φ m + k)‖ + ‖y (φ m + k)‖ := by
      have := norm_le_insert' (c * a k) (y (φ m + k))
      rw [Real.norm_eq_abs] at this
      have h3 := norm_sub_norm_le (c * a k) (y (φ m + k))
      rw [Real.norm_eq_abs] at h3
      linarith
    linarith
  have hlim0 : Tendsto (fun m => ‖x (φ m) - y‖ + ‖y (φ m + k)‖) atTop (𝓝 0) := by
    simpa using hf.add hg
  have : |c * a k| ≤ 0 := ge_of_tendsto' hlim0 hle
  have : c * a k = 0 := abs_nonpos_iff.mp this
  exact (mul_eq_zero.mp this).resolve_left hc0.ne'

theorem bwd (a : ℕ → ℝ) (T : L2 →L[ℝ] L2)
    (hT : ∀ i j : ℕ, T (lp.single 2 j 1) i = a (Int.natAbs ((i : ℤ) - (j : ℤ))))
    (ha : ∀ k, a k = 0) : IsCompactOperator T := by
  have hs : ∀ j, T (lp.single 2 j 1) = 0 := by
    intro j; ext i; simp [hT, ha]
  have hT0 : T = 0 := by
    refine ContinuousLinearMap.ext (fun f => ?_)
    have hsum := lp.hasSum_single (E := fun _ : ℕ => ℝ) (p := 2) (by norm_num) f
    have := hsum.map T T.continuous
    have e : (T ∘ fun i => lp.single 2 i (f i)) = fun _ => 0 := by
      funext i
      simp only [Function.comp_apply]
      have : lp.single 2 i (f i) = f i • lp.single (E := fun _ : ℕ => ℝ) 2 i (1 : ℝ) := by
        rw [← lp.single_smul, smul_eq_mul, mul_one]
      rw [this, map_smul, hs, smul_zero]
    rw [e] at this
    simpa using this.unique hasSum_zero
  rw [hT0]
  exact isCompactOperator_zero

end OMA.P_mo_69419

theorem OMA.solution : type_of% @OMA.S_mo_69419.main := by
  refine ⟨fun a T hT => ⟨fun hc k => OMA.P_mo_69419.fwd a T hT hc k, OMA.P_mo_69419.bwd a T hT⟩, ?_⟩
  intro h
  let a : ℕ → ℝ := fun k => if k = 0 then 1 else 0
  have hsum : Summable (fun i => a i ^ 2) := by
    have e : (fun i => a i ^ 2) = fun i => if i = 0 then (1 : ℝ) else 0 := by
      funext i; by_cases hi : i = 0 <;> simp [a, hi]
    rw [e]
    exact (hasSum_ite_eq 0 (1 : ℝ)).summable
  have hT : ∀ i j : ℕ, (ContinuousLinearMap.id ℝ OMA.P_mo_69419.L2) (lp.single 2 j 1) i
      = a (Int.natAbs ((i : ℤ) - (j : ℤ))) := by
    intro i j
    simp only [ContinuousLinearMap.id_apply, lp.single_apply, Pi.single_apply, a]
    by_cases hij : i = j
    · subst hij; simp
    · have : Int.natAbs ((i : ℤ) - (j : ℤ)) ≠ 0 := by omega
      simp [hij, this]
  have hc := h a hsum _ hT
  have := OMA.P_mo_69419.fwd a _ hT hc 0
  simp [a] at this
