import OMAStatements.S_mo_268475
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_268475.main := by
  intro k _ _ _
  refine ⟨LinearMap.proj 1, ?_, ?_⟩
  · intro h
    have := LinearMap.congr_fun h (fun _ => 1)
    simp at this
  · intro g f f' hq
    have h2 : (2 : k) = 0 := by
      have := CharP.cast_eq_zero k 2
      exact_mod_cast this
    have hdet := g.2
    rw [Matrix.det_fin_two] at hdet
    have e1 := hq ![1, 0]
    have e2 := hq ![0, 1]
    have e3 := hq ![1, 1]
    simp only [OMA.S_mo_268475.quad, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.transpose_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at e1 e2 e3
    simp only [LinearMap.coe_proj, Function.eval]
    set p := (g : Matrix (Fin 2) (Fin 2) k) 0 0
    set q := (g : Matrix (Fin 2) (Fin 2) k) 0 1
    set r := (g : Matrix (Fin 2) (Fin 2) k) 1 0
    set s := (g : Matrix (Fin 2) (Fin 2) k) 1 1
    linear_combination e3 - e1 - e2 + f 1 * hdet
      + (f 0 * p * r + f 2 * q * s + f 1 * q * r) * h2
