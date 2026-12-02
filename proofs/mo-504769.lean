import OMAStatements.S_mo_504769
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_504769.main := by
  intro G _ A B
  constructor
  · intro h
    rw [eq_bot_iff]
    intro x hx
    rw [Subgroup.mem_inf] at hx
    have h1 : (fun p : A × B => (p.1 : G) * (p.2 : G)) (⟨x, hx.1⟩, 1) =
        (fun p : A × B => (p.1 : G) * (p.2 : G)) (1, ⟨x, hx.2⟩) := by
      simp
    have h2 := congrArg (fun p : A × B => (p.1 : G)) (h h1)
    simpa using h2
  · intro h p q hpq
    simp only at hpq
    have key : (q.1 : G)⁻¹ * (p.1 : G) = (q.2 : G) * (p.2 : G)⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← hpq]
      group
    have hA : (q.1 : G)⁻¹ * (p.1 : G) ∈ A := A.mul_mem (A.inv_mem q.1.2) p.1.2
    have hB : (q.1 : G)⁻¹ * (p.1 : G) ∈ B := by
      rw [key]; exact B.mul_mem q.2.2 (B.inv_mem p.2.2)
    have hmem : (q.1 : G)⁻¹ * (p.1 : G) ∈ A ⊓ B := Subgroup.mem_inf.mpr ⟨hA, hB⟩
    rw [h, Subgroup.mem_bot] at hmem
    have e1 : (p.1 : G) = (q.1 : G) := by
      rw [inv_mul_eq_one] at hmem; exact hmem.symm
    have e2 : (p.2 : G) = (q.2 : G) := by
      rw [e1] at hpq; exact mul_left_cancel hpq
    exact Prod.ext (Subtype.ext e1) (Subtype.ext e2)
