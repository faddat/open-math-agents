import OMAStatements.S_mo_248557
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_248557.main := by
  intro X _ p q a b ha hb
  have hm0 : 0 ≤ min a b := le_min ha hb
  refine ⟨fun x y => ?_, ?_⟩
  · have htri : dist p q ≤ dist x p + dist x y + dist y q := by
      linarith [dist_triangle p x q, dist_triangle x y q, dist_comm p x]
    have h1 := mul_le_mul_of_nonneg_left htri hm0
    have h2 := mul_le_mul_of_nonneg_right (min_le_left a b) (dist_nonneg (x := x) (y := y))
    have h3 := mul_le_mul_of_nonneg_right (min_le_right a b) (add_nonneg (dist_nonneg (x := x) (y := p)) (dist_nonneg (x := y) (y := q)))
    nlinarith
  · rcases le_total a b with hab | hab
    · exact ⟨p, q, by rw [min_eq_left hab]; simp⟩
    · exact ⟨p, p, by rw [min_eq_right hab]; simp⟩
