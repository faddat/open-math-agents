import OMAStatements.S_mo_450720
import Mathlib

namespace OMAH450720
open Quaternion OMA.S_mo_450720
theorem fr (q : ℍ[ℝ]) : (φ q).re = q.re := rfl
theorem fi (q : ℍ[ℝ]) : (φ q).imI = -q.imI := rfl
theorem fj (q : ℍ[ℝ]) : (φ q).imJ = q.imJ := rfl
theorem fk (q : ℍ[ℝ]) : (φ q).imK = q.imK := rfl
theorem qr : qi.re = 0 := rfl
theorem qi1 : qi.imI = 1 := rfl
theorem qj : qi.imJ = 0 := rfl
theorem qk : qi.imK = 0 := rfl
end OMAH450720

open Quaternion OMA.S_mo_450720 in
theorem OMA.solution : type_of% @OMA.S_mo_450720.main := by
  have hinv : qi⁻¹ = -qi := by
    apply inv_eq_of_mul_eq_one_right
    apply Quaternion.ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add, Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg, Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one, OMAH450720.fr, OMAH450720.fi, OMAH450720.fj, OMAH450720.fk, OMAH450720.qr, OMAH450720.qi1, OMAH450720.qj, OMAH450720.qk] <;> norm_num
  refine ⟨fun p q => ?_, fun r q => ?_, ?_, fun p q => ?_, fun q => ?_, fun q => ?_⟩
  all_goals (try rw [hinv])
  all_goals (apply Quaternion.ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add, Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star, Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg, Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one, OMAH450720.fr, OMAH450720.fi, OMAH450720.fj, OMAH450720.fk, OMAH450720.qr, OMAH450720.qi1, OMAH450720.qj, OMAH450720.qk] <;> ring)
