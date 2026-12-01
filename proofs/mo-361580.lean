import OMAStatements.S_mo_361580
import Mathlib

open OMA.S_mo_361580

private theorem onF_apply {G X H : Type*} [Group G] [MulAction G X] [Group H] (g : G)
    (f : X → H) (x : X) : (onFunctions G X H g) f x = f (g⁻¹ • x) := rfl

theorem OMA.solution : type_of% @OMA.S_mo_361580.main := by
  intro G X H _ _ _ φ
  constructor
  · intro hc
    have h1 : ∀ x, φ 1 x = 1 := by
      intro x
      have := hc 1 1 x
      rw [one_mul, one_smul] at this
      exact (mul_eq_left.mp this.symm)
    refine ⟨MonoidHom.mk' (fun g => (⟨fun x => φ g (g⁻¹ • x), g⟩ :
        (X → H) ⋊[onFunctions G X H] G)) ?_, fun g => rfl, fun g x => ?_⟩
    · intro g k
      ext x
      · simp only [SemidirectProduct.mul_left, Pi.mul_apply, onF_apply]
        rw [hc, mul_inv_rev, mul_smul, smul_inv_smul]
      · rfl
    · simp [smul_smul]
  · rintro ⟨s, hr, hl⟩ g k x
    have hm := congrArg SemidirectProduct.left (map_mul s g k)
    have hx := congrFun hm ((g * k) • x)
    simp only [SemidirectProduct.mul_left, Pi.mul_apply, onF_apply, hr] at hx
    rw [hl] at hx
    rw [hx, ← hl g (k • x), ← hl k x, smul_smul, smul_smul, ← mul_assoc, inv_mul_cancel,
      one_mul]
