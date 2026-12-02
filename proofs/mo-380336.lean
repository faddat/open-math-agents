import OMAStatements.S_mo_380336
import Mathlib

open OMA.S_mo_380336

theorem OMA.solution : type_of% @OMA.S_mo_380336.main := by
  refine ⟨⟨SimpleGraph.Coloring.mk (fun v : Fin 3 ⊕ Fin 3 => Sum.elim (fun _ => (0 : Fin 2))
    (fun _ => 1) v) ?_⟩, ?_, ?_⟩
  · intro u v h
    rcases u with u | u <;> rcases v with v | v <;> simp_all
  · intro v
    rcases v with i | i <;> fin_cases i <;> rfl
  · rintro ⟨c, hc, hadj⟩
    have l0 := hc (Sum.inl 0); have l1 := hc (Sum.inl 1); have l2 := hc (Sum.inl 2)
    have r0 := hc (Sum.inr 0); have r1 := hc (Sum.inr 1); have r2 := hc (Sum.inr 2)
    simp [L] at l0 l1 l2 r0 r1 r2
    have a00 := hadj (Sum.inl 0) (Sum.inr 0) (by simp)
    have a01 := hadj (Sum.inl 0) (Sum.inr 1) (by simp)
    have a02 := hadj (Sum.inl 0) (Sum.inr 2) (by simp)
    have a10 := hadj (Sum.inl 1) (Sum.inr 0) (by simp)
    have a11 := hadj (Sum.inl 1) (Sum.inr 1) (by simp)
    have a12 := hadj (Sum.inl 1) (Sum.inr 2) (by simp)
    have a20 := hadj (Sum.inl 2) (Sum.inr 0) (by simp)
    have a21 := hadj (Sum.inl 2) (Sum.inr 1) (by simp)
    have a22 := hadj (Sum.inl 2) (Sum.inr 2) (by simp)
    omega
