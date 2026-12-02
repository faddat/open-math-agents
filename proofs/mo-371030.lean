import OMAStatements.S_mo_371030
import Mathlib

open OMA.S_mo_371030 in
theorem OMA.solution : type_of% @OMA.S_mo_371030.main := by
  refine ⟨⟨fun x => ?_, fun x y h => ?_, fun x => ?_, fun x => add_zero x, fun x y => ?_,
    fun x => mul_zero x, fun x y => ?_⟩, fun a => ⟨⊤, ?_⟩⟩
  · unfold S
    intro h
    have := (add_eq_zero.1 h).2
    exact one_ne_zero this
  · unfold S at h
    exact WithTop.add_right_cancel ENat.one_ne_top h
  · induction x using ENat.recTopCoe with
    | top => exact Or.inr ⟨⊤, by simp [S]⟩
    | coe n =>
      cases n with
      | zero => exact Or.inl rfl
      | succ k => exact Or.inr ⟨(k : ℕ∞), by simp [S]⟩
  · unfold S; rw [add_assoc]
  · unfold S; rw [mul_add, mul_one]
  · unfold S; simp
