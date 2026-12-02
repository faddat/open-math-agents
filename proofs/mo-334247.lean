import OMAStatements.S_mo_334247
import Mathlib

open MvPolynomial OMA.S_mo_334247 in
theorem OMA.solution : type_of% @OMA.S_mo_334247.main := by
  intro k _ _
  have hX : ∀ i : Fin 2, (X i : MvPolynomial (Fin 2) k) = monomial (Finsupp.single i 1) 1 :=
    fun i => rfl
  have hnX : ∀ i : Fin 2, (-X i : MvPolynomial (Fin 2) k) = monomial (Finsupp.single i 1) (-1) := by
    intro i; rw [hX, ← map_neg]
  have suppX : ∀ i : Fin 2, (X i : MvPolynomial (Fin 2) k).support = {Finsupp.single i 1} :=
    fun i => support_X
  have suppnX : ∀ i : Fin 2, (-X i : MvPolynomial (Fin 2) k).support = {Finsupp.single i 1} :=
    fun i => by rw [support_neg, support_X]
  have w0 : wdeg (Finsupp.single (0 : Fin 2) 1) = 1 := by simp [wdeg]
  have w1 : wdeg (Finsupp.single (1 : Fin 2) 1) = -1 := by simp [wdeg]
  have hne : (X 0 : MvPolynomial (Fin 2) k) ≠ X 1 := by
    intro h; exact absurd (X_injective h) (by decide)
  constructor
  · refine ⟨X 0, X 1 - X 0, X 0, -X 0, 1, 1, ⟨1, one_ne_zero, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [pderiv_X]
    · intro h
      have h2 : (X 1 - X 0 : MvPolynomial (Fin 2) k) = X 1 := (Prod.mk.inj h).2
      have h3 : (X 0 : MvPolynomial (Fin 2) k) = 0 := by
        have := congrArg (fun z => X 1 - z) h2; simpa using this
      exact X_ne_zero _ h3
    · refine ⟨X_ne_zero _, fun s hs => ?_, fun s hs => ?_⟩
      · rw [suppX, Finset.mem_singleton] at hs; rw [hs, w0]
      · simp at hs
    · refine ⟨neg_ne_zero.2 (X_ne_zero _), fun s hs => ?_, fun s hs => ?_⟩
      · rw [suppnX, Finset.mem_singleton] at hs; rw [hs, w0]
      · rw [show (X 1 - X 0 - -X 0 : MvPolynomial (Fin 2) k) = X 1 by ring, suppX,
          Finset.mem_singleton] at hs
        rw [hs, w1]; norm_num
    · exact ⟨_, 1, one_ne_zero, hX 0⟩
    · exact ⟨_, -1, neg_ne_zero.2 one_ne_zero, hnX 0⟩
    · ring
  · refine ⟨-X 0, -X 1, -X 0, -X 1, 1, -1, ⟨1, one_ne_zero, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [pderiv_X]
    · intro h
      have h2 : (-X 0 : MvPolynomial (Fin 2) k) = X 0 := (Prod.mk.inj h).1
      have h3 : (2 : MvPolynomial (Fin 2) k) * X 0 = 0 := by
        rw [two_mul]; nth_rewrite 1 [← h2]; ring
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact two_ne_zero h4
      · exact X_ne_zero _ h4
    · refine ⟨neg_ne_zero.2 (X_ne_zero _), fun s hs => ?_, fun s hs => ?_⟩
      · rw [suppnX, Finset.mem_singleton] at hs; rw [hs, w0]
      · simp at hs
    · refine ⟨neg_ne_zero.2 (X_ne_zero _), fun s hs => ?_, fun s hs => ?_⟩
      · rw [suppnX, Finset.mem_singleton] at hs; rw [hs, w1]
      · simp at hs
    · exact ⟨_, -1, neg_ne_zero.2 one_ne_zero, hnX 0⟩
    · exact ⟨_, -1, neg_ne_zero.2 one_ne_zero, hnX 1⟩
    · norm_num
