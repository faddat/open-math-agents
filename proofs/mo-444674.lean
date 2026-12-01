import OMAStatements.S_mo_444674
import Mathlib
open scoped Matrix
open Matrix

def PP : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 2, -1]
noncomputable def QQ : Matrix (Fin 2) (Fin 2) ℂ := !![1/3, 1/3; 2/3, -1/3]

lemma PQ : PP * QQ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [PP, QQ, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

lemma QP_inv : PP⁻¹ = QQ := Matrix.inv_eq_right_inv PQ

lemma PP_unit : IsUnit PP := by
  rw [Matrix.isUnit_iff_isUnit_det]
  exact Matrix.isUnit_det_of_right_inverse PQ

lemma tA (t : ℂ) : t • OMA.S_mo_444674.systemMatrix = PP * diagonal ![2 * t, -t] * PP⁻¹ := by
  rw [QP_inv]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [PP, QQ, OMA.S_mo_444674.systemMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul_diagonal] <;> ring

lemma expA (t : ℂ) (z : Fin 2 → ℂ) :
    NormedSpace.exp (t • OMA.S_mo_444674.systemMatrix) *ᵥ z =
      ![(Complex.exp t ^ 2 * (z 0 + z 1) + (Complex.exp t)⁻¹ * (2 * z 0 - z 1)) / 3,
        (2 * Complex.exp t ^ 2 * (z 0 + z 1) - (Complex.exp t)⁻¹ * (2 * z 0 - z 1)) / 3] := by
  rw [tA, Matrix.exp_conj _ _ PP_unit, Matrix.exp_diagonal, QP_inv]
  have h1 : NormedSpace.exp (![2 * t, -t] : Fin 2 → ℂ) = ![Complex.exp t ^ 2, (Complex.exp t)⁻¹] := by
    rw [Pi.exp_def]
    ext i; fin_cases i
    · simp [← Complex.exp_eq_exp_ℂ, ← Complex.exp_nat_mul]
    · simp [← Complex.exp_eq_exp_ℂ, Complex.exp_neg]
  rw [h1]
  ext i; fin_cases i <;>
    simp [PP, QQ, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul_diagonal] <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_444674.main := by
  intro z₀ hz
  have hU0 : 2 * z₀ 0 - z₀ 1 ≠ 0 := by
    intro h; apply hz; unfold OMA.S_mo_444674.cubic; rw [h]; ring
  have hV0 : z₀ 0 + z₀ 1 ≠ 0 := by
    intro h; apply hz; unfold OMA.S_mo_444674.cubic; rw [h]; ring
  ext z
  simp only [Set.mem_range, Set.mem_setOf_eq]
  constructor
  · rintro ⟨t, rfl⟩
    rw [expA]
    unfold OMA.S_mo_444674.cubic
    have ha : Complex.exp t ≠ 0 := Complex.exp_ne_zero t
    simp
    field_simp
    ring
  · intro hzc
    unfold OMA.S_mo_444674.cubic at hzc hz
    have hU : 2 * z 0 - z 1 ≠ 0 := by
      intro h; rw [h] at hzc; apply hz; rw [← hzc]; ring
    have hV : z 0 + z 1 ≠ 0 := by
      intro h; rw [h] at hzc; apply hz; rw [← hzc]; ring
    set a : ℂ := (2 * z₀ 0 - z₀ 1) / (2 * z 0 - z 1) with ha_def
    have ha : a ≠ 0 := div_ne_zero hU0 hU
    refine ⟨Complex.log a, ?_⟩
    rw [expA, Complex.exp_log ha]
    have e1 : a⁻¹ * (2 * z₀ 0 - z₀ 1) = 2 * z 0 - z 1 := by
      rw [ha_def]; field_simp
    have e2 : a ^ 2 * (z₀ 0 + z₀ 1) = z 0 + z 1 := by
      rw [ha_def]; field_simp
      linear_combination (-1) * hzc
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      rw [e1, e2]; ring
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [mul_assoc, e1, e2]; ring
