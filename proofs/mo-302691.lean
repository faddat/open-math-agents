import OMAStatements.S_mo_302691
import Mathlib

open OMA.S_mo_302691

theorem OMA.solution : type_of% @OMA.S_mo_302691.main := by
  intro G _ δ hpos ⟨g, hg⟩
  have hl : Real.log (δ g) ≠ 0 := by
    intro h
    rcases Real.log_eq_zero.mp h with h | h | h
    · exact (hpos g).ne' h
    · exact hg h
    · linarith [hpos g]
  let c : ℝ := Real.pi / Real.log (δ g)
  refine ⟨{ toFun := fun x => Complex.exp (((c * Real.log (δ x) : ℝ) : ℂ) * Complex.I),
            map_one' := by simp,
            map_mul' := by
              intro x y
              simp only [map_mul]
              rw [Real.log_mul (hpos x).ne' (hpos y).ne', ← Complex.exp_add]
              congr 1
              push_cast; ring }, g, ?_⟩
  simp only [MonoidHom.coe_mk, OneHom.coe_mk]
  have : c * Real.log (δ g) = Real.pi := by
    simp only [c]; field_simp
  rw [this]
  exact Complex.exp_pi_mul_I
