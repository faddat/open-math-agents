import OMAStatements.S_mo_389251
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_389251.main := by
  intro n a q k _
  rw [eq_div_iff (pow_ne_zero _ (Complex.exp_ne_zero _)), Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [q, ← Complex.exp_nat_mul]
  rw [div_mul_eq_mul_div, eq_div_iff (Complex.exp_ne_zero _), mul_assoc, mul_assoc, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 2
  push_cast
  ring
