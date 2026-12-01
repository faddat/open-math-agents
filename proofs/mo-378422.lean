import OMAStatements.S_mo_378422
import Mathlib

/-!
Take the commutative, non-unital C*-algebra `A = ℂ × C₀(ℝ, ℂ)`.  A projection of `C₀(ℝ, ℂ)` takes
only the values `0` and `1`, so it is constant on the connected line, and vanishing at infinity
forces it to be `0`.  Hence the nonzero projections of `A` are `(1, 0)` alone (it is not a unit,
since `C₀(ℝ, ℂ) ≠ 0`), and the set of nontrivial projections is a single point: nonempty,
compact and connected.  `A` is commutative, so it is not isomorphic to `M₂(ℂ)`.
-/

open scoped ZeroAtInfty

namespace OMA.S_mo_378422.Proof

open Filter Topology

abbrev A := ℂ × C₀(ℝ, ℂ)

theorem proj_zero (f : C₀(ℝ, ℂ)) (h : f * f = f) : f = 0 := by
  have hv : ∀ x, f x = 0 ∨ f x = 1 := by
    intro x
    have hx : f x * f x = f x := by
      have := congrArg (fun g : C₀(ℝ, ℂ) => g x) h
      simpa using this
    have : f x * (f x - 1) = 0 := by rw [mul_sub, hx, mul_one, sub_self]
    rcases mul_eq_zero.mp this with h0 | h1
    · left; exact h0
    · right; linear_combination h1
  let S : Set ℝ := {x | f x = 1}
  have hS : IsClopen S := by
    constructor
    · rw [← isOpen_compl_iff]
      have : Sᶜ = {x | f x = 0} := by
        ext x
        simp only [S, Set.mem_compl_iff, Set.mem_setOf_eq]
        rcases hv x with h0 | h1
        · simp [h0]
        · simp [h1]
      rw [this]
      have : {x | f x = 0} = {x | f x ∈ Metric.ball (0 : ℂ) (1 / 2)} := by
        ext x
        simp only [Set.mem_setOf_eq, Metric.mem_ball, dist_zero_right]
        rcases hv x with h0 | h1
        · simp [h0]
        · simp [h1]; norm_num
      rw [this]
      exact Metric.isOpen_ball.preimage f.continuous
    · have : S = {x | f x ∈ Metric.ball (1 : ℂ) (1 / 2)} := by
        ext x
        simp only [S, Set.mem_setOf_eq, Metric.mem_ball]
        rcases hv x with h0 | h1
        · simp [h0]; norm_num
        · simp [h1]
      rw [this]
      exact Metric.isOpen_ball.preimage f.continuous
  rcases isClopen_iff.mp hS with h0 | h1
  · ext x
    rcases hv x with hx | hx
    · simpa using hx
    · have : x ∈ S := hx
      rw [h0] at this
      exact absurd this (Set.notMem_empty x)
  · exfalso
    have hlim : Tendsto (f : ℝ → ℂ) (cocompact ℝ) (𝓝 0) := f.zero_at_infty'
    have hconst : (f : ℝ → ℂ) = fun _ => 1 := by
      funext x
      have : x ∈ S := by rw [h1]; trivial
      exact this
    rw [hconst] at hlim
    have := tendsto_nhds_unique tendsto_const_nhds hlim
    exact one_ne_zero this

/-- A nonzero element of `C₀(ℝ, ℂ)`. -/
noncomputable def g : C₀(ℝ, ℂ) where
  toFun x := ((Real.exp (-(x ^ 2)) : ℝ) : ℂ)
  continuous_toFun := by fun_prop
  zero_at_infty' := by
    have h1 : Tendsto (fun x : ℝ => x ^ 2) (cocompact ℝ) atTop := by
      have := tendsto_norm_cocompact_atTop (E := ℝ)
      have h2 := this.atTop_mul_atTop₀ this
      refine h2.congr ?_
      intro x
      simp only [Real.norm_eq_abs]
      rw [← sq, sq_abs]
    have h3 := Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
    have h4 := (Complex.continuous_ofReal.tendsto 0).comp h3
    simpa [Function.comp_def] using h4

theorem g_ne : g ≠ 0 := by
  intro h
  have := congrArg (fun f : C₀(ℝ, ℂ) => f 0) h
  simp [g] at this

end OMA.S_mo_378422.Proof

open OMA.S_mo_378422.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_378422.main := by
  refine ⟨A, inferInstance, ?_⟩
  intro P
  have hP : P = {((1 : ℂ), (0 : C₀(ℝ, ℂ)))} := by
    ext ⟨a, f⟩
    simp only [P, Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, hidem, hne, _⟩
      have h1 : a * a = a := congrArg Prod.fst hidem
      have h2 : f * f = f := congrArg Prod.snd hidem
      have hf := proj_zero f h2
      subst hf
      have ha : a = 0 ∨ a = 1 := by
        have : a * (a - 1) = 0 := by rw [mul_sub, h1, mul_one, sub_self]
        rcases mul_eq_zero.mp this with h0 | h0
        · left; exact h0
        · right; linear_combination h0
      rcases ha with ha | ha
      · exact absurd (by rw [ha]; rfl) hne
      · rw [ha]
    · rintro h
      rw [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [IsSelfAdjoint, Prod.star_def]
        simp
      · ext <;> simp
      · intro h0
        have := congrArg Prod.fst h0
        simp at this
      · intro hunit
        have := (hunit ((0 : ℂ), g)).1
        have h2 := congrArg Prod.snd this
        simp only [Prod.snd_mul, zero_mul] at h2
        exact g_ne h2.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨φ, hφ⟩
    let X : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
    let Y : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]
    obtain ⟨x, hx⟩ := hφ.2 X
    obtain ⟨y, hy⟩ := hφ.2 Y
    have hcomm : x * y = y * x := mul_comm x y
    have hXY : X * Y = Y * X := by
      rw [← hx, ← hy, ← map_mul, ← map_mul, hcomm]
    have := congrFun (congrFun hXY 0) 0
    simp [X, Y, Matrix.mul_apply, Fin.sum_univ_two] at this
  · rw [hP]; exact Set.singleton_nonempty _
  · rw [hP]; exact isCompact_singleton
  · rw [hP]; exact isConnected_singleton
