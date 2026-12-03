import OMAStatements.S_mo_429424
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_429424.main := by
  refine ⟨{ toFun := fun p => ⟨(p.1.1, p.1.1*p.1.2+1), p.2.1, p.2.2.2, ?_⟩,
            invFun := fun q => ⟨(q.1.1, (q.1.2 - 1)/q.1.1), q.2.1, ?_, ?_⟩,
            left_inv := fun p => Subtype.ext (Prod.ext rfl ?_),
            right_inv := fun q => Subtype.ext (Prod.ext rfl ?_) }, fun p => rfl⟩
  · intro h
    have h0 : p.1.1 * p.1.2 = 0 := by linear_combination h
    rcases mul_eq_zero.mp h0 with h' | h'
    · exact p.2.1 h'
    · exact p.2.2.1 h'
  · exact div_ne_zero (sub_ne_zero.mpr q.2.2.2) q.2.1
  · rw [show q.1.1 * ((q.1.2 - 1)/q.1.1) + 1 = q.1.2 by rw [mul_comm, div_mul_cancel₀ _ q.2.1]; ring]; exact q.2.2.1
  · have := p.2.1
    show (p.1.1 * p.1.2 + 1 - 1) / p.1.1 = p.1.2
    field_simp <;> ring
  · have := q.2.1
    show q.1.1 * ((q.1.2 - 1) / q.1.1) + 1 = q.1.2
    rw [mul_comm, div_mul_cancel₀ _ this]; ring
