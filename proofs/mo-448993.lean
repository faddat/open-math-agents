import OMAStatements.S_mo_448993
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_448993.main := by
  refine ⟨0, fun x y => by simp, ⟨fun inst => ?_⟩⟩
  letI := inst
  have key : ∀ a : OMA.S_mo_448993.Aᵐᵒᵖ, a * a = 0 → a • (1 : OMA.S_mo_448993.K) = 0 := by
    intro a ha
    have h : a • (a • (1 : OMA.S_mo_448993.K)) = 0 := by rw [← mul_smul, ha, zero_smul]
    rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) (a • (1 : OMA.S_mo_448993.K)) with h1 | h1
    · exact h1
    · rw [h1] at h
      rw [h1] at h
      exact absurd h (by decide)
  have h12 : (MulOpposite.op (!![0, 1; 0, 0] : OMA.S_mo_448993.A)) *
      MulOpposite.op (!![0, 1; 0, 0] : OMA.S_mo_448993.A) = 0 := by
    apply MulOpposite.unop_injective; decide +kernel
  have h21 : (MulOpposite.op (!![0, 0; 1, 0] : OMA.S_mo_448993.A)) *
      MulOpposite.op (!![0, 0; 1, 0] : OMA.S_mo_448993.A) = 0 := by
    apply MulOpposite.unop_injective; decide +kernel
  have hone : (1 : OMA.S_mo_448993.Aᵐᵒᵖ) =
      MulOpposite.op (!![0, 0; 1, 0] : OMA.S_mo_448993.A) *
        MulOpposite.op (!![0, 1; 0, 0] : OMA.S_mo_448993.A) +
      MulOpposite.op (!![0, 1; 0, 0] : OMA.S_mo_448993.A) *
        MulOpposite.op (!![0, 0; 1, 0] : OMA.S_mo_448993.A) := by
    apply MulOpposite.unop_injective; decide +kernel
  have : (1 : OMA.S_mo_448993.K) = 0 := by
    calc (1 : OMA.S_mo_448993.K) = (1 : OMA.S_mo_448993.Aᵐᵒᵖ) • (1 : OMA.S_mo_448993.K) :=
          (one_smul _ _).symm
      _ = 0 := by
        rw [hone, add_smul, mul_smul, mul_smul, key _ h12, key _ h21, smul_zero, smul_zero,
          add_zero]
  exact absurd this (by decide)
