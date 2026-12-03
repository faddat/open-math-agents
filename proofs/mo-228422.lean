import OMAStatements.S_mo_228422
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_228422.main := by
  intro G _ _ α χ
  have hu : ∀ g h : G, ((α (g * h) : ℤˣ) : ℤ) = (α g : ℤ) * (α h : ℤ) := by
    intro g h; rw [map_mul, Units.val_mul]
  have hsq : ∀ g : G, (α g : ℤ) * (α g : ℤ) = 1 := fun g => by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  constructor
  · rintro ⟨h1, -, h3⟩
    let ρ : G →* Circle :=
      { toFun := fun g => χ g ^ (α g : ℤ)
        map_one' := by simp [h1]
        map_mul' := by
          intro g h
          show χ (g * h) ^ ((α (g * h) : ℤˣ) : ℤ) = χ g ^ (α g : ℤ) * χ h ^ (α h : ℤ)
          rw [h3, mul_zpow, ← zpow_mul, ← zpow_mul, hu]
          have e1 : (α h : ℤ) * ((α g : ℤ) * (α h : ℤ)) = (α g : ℤ) := by
            linear_combination (α g : ℤ) * hsq h
          have e2 : (α g : ℤ) * ((α g : ℤ) * (α h : ℤ)) = (α h : ℤ) := by
            linear_combination (α h : ℤ) * hsq g
          rw [e1, e2] }
    refine ⟨ρ, fun g => ?_, fun ρ' hρ' => ?_⟩
    · show χ g = (χ g ^ (α g : ℤ)) ^ (α g : ℤ)
      rw [← zpow_mul, hsq, zpow_one]
    · ext1 g
      show ρ' g = χ g ^ (α g : ℤ)
      rw [hρ' g, ← zpow_mul, hsq, zpow_one]
  · rintro ⟨ρ, hρ, -⟩
    refine ⟨?_, fun g h => ?_, fun g h => ?_⟩
    · rw [hρ 1, map_one, one_zpow]
    · rw [hρ, hρ, hu, hu, map_mul, map_mul, mul_comm (ρ g), mul_comm (α g : ℤ)]
    · rw [hρ, hρ, hρ, hu, map_mul, mul_zpow, ← zpow_mul, ← zpow_mul]
      rw [mul_comm (α h : ℤ) (α g : ℤ)]
