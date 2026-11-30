import OMAStatements.S_mo_165534
import Mathlib

open OMA.S_mo_165534 Polynomial

noncomputable def diffPoly {n : ℕ} (x y : Fin n → ℝ) : ℝ[X] :=
  ∑ i : Fin n, C (x i - y i) * X ^ (i : ℕ)

theorem diffPoly_eval {n : ℕ} (x y : Fin n → ℝ) (t : ℝ) :
    (diffPoly x y).eval t =
      dotProduct (fun i : Fin n => t ^ (i : ℕ)) x - dotProduct (fun i : Fin n => t ^ (i : ℕ)) y := by
  simp only [diffPoly, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X, dotProduct,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem diffPoly_ne {n : ℕ} {x y : Fin n → ℝ} (h : x ≠ y) : diffPoly x y ≠ 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  intro h0
  have hc := congrArg (fun p : ℝ[X] => p.coeff (j : ℕ)) h0
  simp only [diffPoly, finset_sum_coeff, coeff_C_mul_X_pow, coeff_zero] at hc
  rw [Finset.sum_eq_single j] at hc
  · simp at hc
    exact hj (sub_eq_zero.1 hc)
  · intro b _ hb
    rw [if_neg]
    intro e
    exact hb (Fin.ext e.symm)
  · simp

theorem exists_inj {n : ℕ} (F : Set (Fin n → ℝ)) (hF : F.Finite) :
    ∃ w : Fin n → ℝ, F.InjOn (dotProduct w) := by
  classical
  set bad : Set ℝ := ⋃ p ∈ {p : (Fin n → ℝ) × (Fin n → ℝ) | p ∈ F ×ˢ F ∧ p.1 ≠ p.2},
    {t | IsRoot (diffPoly p.1 p.2) t} with hbad
  have hfin : bad.Finite := by
    apply Set.Finite.biUnion
    · exact (hF.prod hF).subset (fun p hp => hp.1)
    · intro p hp
      exact Polynomial.finite_setOf_isRoot (diffPoly_ne hp.2)
  obtain ⟨t, ht⟩ := hfin.infinite_compl.nonempty
  refine ⟨fun i => t ^ (i : ℕ), fun x hx y hy hxy => ?_⟩
  by_contra hne
  apply ht
  rw [hbad, Set.mem_iUnion₂]
  refine ⟨(x, y), ⟨⟨hx, hy⟩, hne⟩, ?_⟩
  show IsRoot _ _
  rw [IsRoot, diffPoly_eval, hxy, sub_self]

theorem OMA.solution : type_of% @OMA.S_mo_165534.main := by
  intro n N S _ B hB
  refine ⟨?_, ?_⟩
  · apply exists_inj
    have hfin : (Set.pi Set.univ (fun i => projection (B i) (S : Set (Point n)))).Finite :=
      Set.Finite.pi (fun i => (S.finite_toSet.image _))
    refine (hfin.preimage hB.injOn).subset ?_
    intro x hx
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    exact hx
  · intro V hV ⟨w, hwV, hw⟩
    ext x
    constructor
    · intro hx
      have hxg : x ∈ grid B (S : Set (Point n)) := fun i => hx (B i) (hV ⟨i, rfl⟩)
      obtain ⟨s, hs, hse⟩ := hx w hwV
      have hsg : s ∈ grid B (S : Set (Point n)) := fun i => ⟨s, hs, rfl⟩
      have := hw hsg hxg hse
      rw [← this]
      exact hs
    · intro hx v _
      exact ⟨x, hx, rfl⟩
