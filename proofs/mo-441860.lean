import OMAStatements.S_mo_441860
import Mathlib

open OMA.S_mo_441860

theorem OMA.solution : type_of% @OMA.S_mo_441860.main := by
  intro p _ hp2 ξ
  set χ : MulChar (ZMod p) ℂ := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ) with hχdef
  have hχx : ∀ x : ZMod p, χ x = ((quadraticChar (ZMod p) x : ℤ) : ℂ) := fun x => rfl
  have hχ1 : χ ≠ 1 :=
    (MulChar.ringHomComp_ne_one_iff (Int.cast_injective (α := ℂ))).mpr
      (quadraticChar_ne_one (by rw [ZMod.ringChar_zmod_n]; exact hp2))
  have hχ2 : χ.IsQuadratic := (quadraticChar_isQuadratic (ZMod p)).comp _
  set ψ := ZMod.stdAddChar (N := p) with hψdef
  have hψ : ψ.IsPrimitive := ZMod.isPrimitive_stdAddChar p
  have hnorm1 : ∀ x : ZMod p, x ≠ 0 → ‖χ x‖ = 1 := by
    intro x hx
    rw [hχx]
    rcases quadraticChar_dichotomy hx with h | h <;> rw [h] <;> simp
  -- split off the value at zero
  have hsplit : ∑ x : ZMod p, fLeg p x * ψ (-(ξ * x)) = (∑ x : ZMod p, χ x * ψ (-(ξ * x))) + 1 := by
    have : ∀ x : ZMod p, fLeg p x * ψ (-(ξ * x)) =
        χ x * ψ (-(ξ * x)) + (if x = 0 then 1 else 0) := by
      intro x
      unfold fLeg
      by_cases hx : x = 0
      · subst hx; simp [hχx]
      · simp [hx, hχx]
    rw [Finset.sum_congr rfl fun x _ => this x, Finset.sum_add_distrib]
    simp
  rw [hsplit]
  have hG : ‖gaussSum χ ψ‖ = Real.sqrt p := by
    have hsq := gaussSum_sq hχ1 hχ2 hψ
    have h1 : ‖gaussSum χ ψ‖ ^ 2 = p := by
      rw [← norm_pow, hsq, norm_mul, hnorm1 _ (by
        intro h; have := congrArg ZMod.val h; simp [ZMod.val_neg_one] at this), one_mul,
        ZMod.card]
      simp
    rw [← h1, Real.sqrt_sq (norm_nonneg _)]
  have hmain : ‖∑ x : ZMod p, χ x * ψ (-(ξ * x))‖ ≤ Real.sqrt p := by
    by_cases hξ : ξ = 0
    · subst hξ
      simp [MulChar.sum_eq_zero_of_ne_one hχ1]
    · set u : (ZMod p)ˣ := Units.mk0 (-ξ) (neg_ne_zero.mpr hξ)
      have e : ∑ x : ZMod p, χ x * ψ (-(ξ * x)) = gaussSum χ (AddChar.mulShift ψ u) := by
        unfold gaussSum
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [AddChar.mulShift_apply]
        simp [u, neg_mul]
      have hs := gaussSum_mulShift χ ψ u
      rw [e]
      have hu : ‖χ u‖ = 1 := hnorm1 _ (Units.ne_zero u)
      have : ‖gaussSum χ (AddChar.mulShift ψ u)‖ = ‖gaussSum χ ψ‖ := by
        rw [← hs, norm_mul, hu, one_mul]
      rw [this, hG]
  calc ‖(∑ x : ZMod p, χ x * ψ (-(ξ * x))) + 1‖ ≤ ‖∑ x : ZMod p, χ x * ψ (-(ξ * x))‖ + ‖(1 : ℂ)‖ :=
        norm_add_le _ _
    _ ≤ Real.sqrt p + 1 := by rw [norm_one]; linarith
