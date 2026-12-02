import OMAStatements.S_mo_203833
import Mathlib

namespace OMA.P03833

open Polynomial

theorem coeff_one_pow (p q : ℝ) (m : ℕ) :
    ((C p * X + C q) ^ (m + 1)).coeff 1 = (m + 1) * p * q ^ m := by
  induction m with
  | zero => simp [coeff_C, coeff_X]
  | succ m ih =>
    have h0 : ((C p * X + C q) ^ (m + 1)).coeff 0 = q ^ (m + 1) := by
      rw [coeff_zero_eq_eval_zero]; simp
    rw [pow_succ, mul_add, coeff_add, ← mul_assoc, coeff_mul_X, coeff_mul_C, coeff_mul_C, ih, h0]
    push_cast
    ring

open scoped Classical in
theorem vertex (n : ℕ) (p : ℝ) (v : Fin n) :
    ∑ G : SimpleGraph (Fin n), OMA.S_mo_203833.erProb n p G * (if G.degree v = 1 then 1 else 0) =
      ((C p * X + C (1 - p)) ^ ((⊤ : SimpleGraph (Fin n)).degree v)).coeff 1 := by
  set E := (⊤ : SimpleGraph (Fin n)).edgeFinset with hE
  set A := E.filter (fun e => v ∈ e) with hA
  have hEc : E.card = n.choose 2 := by
    rw [hE, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  have hAc : A.card = (⊤ : SimpleGraph (Fin n)).degree v := by
    rw [← SimpleGraph.card_incidenceFinset_eq_degree, SimpleGraph.incidenceFinset_eq_filter]
  have hdeg : ∀ G : SimpleGraph (Fin n), G.degree v = (G.edgeFinset.filter (fun e => v ∈ e)).card := by
    intro G
    rw [← SimpleGraph.card_incidenceFinset_eq_degree, SimpleGraph.incidenceFinset_eq_filter]
  let F : Finset (Sym2 (Fin n)) → ℝ := fun t =>
    p ^ t.card * (1 - p) ^ (n.choose 2 - t.card) *
      (if (t.filter (fun e => v ∈ e)).card = 1 then 1 else 0)
  have step1 : ∑ G : SimpleGraph (Fin n),
      OMA.S_mo_203833.erProb n p G * (if G.degree v = 1 then 1 else 0) =
      ∑ t ∈ E.powerset, F t := by
    refine Finset.sum_nbij' (fun G : SimpleGraph (Fin n) => G.edgeFinset)
      (fun t : Finset (Sym2 (Fin n)) => SimpleGraph.fromEdgeSet (↑t : Set (Sym2 (Fin n))))
      ?_ ?_ ?_ ?_ ?_
    · intro G _
      rw [Finset.mem_powerset, hE, SimpleGraph.edgeFinset_subset_edgeFinset]
      exact le_top
    · intro t _
      exact Finset.mem_univ _
    · intro G _
      rw [SimpleGraph.coe_edgeFinset, SimpleGraph.fromEdgeSet_edgeSet]
    · intro t ht
      rw [Finset.mem_powerset] at ht
      apply Finset.coe_injective
      rw [SimpleGraph.coe_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet]
      ext e
      simp only [Set.mem_diff, Finset.mem_coe]
      constructor
      · exact fun h => h.1
      · intro h
        refine ⟨h, ?_⟩
        have := ht h
        rw [hE, SimpleGraph.mem_edgeFinset] at this
        exact SimpleGraph.not_isDiag_of_mem_edgeSet _ this
    · intro G _
      simp only [F, OMA.S_mo_203833.erProb, hdeg]
  have step2 : ∑ t ∈ E.powerset, F t =
      (∏ e ∈ E, (C p * X ^ (if e ∈ A then 1 else 0) + C (1 - p))).coeff 1 := by
    rw [Finset.prod_add, finset_sum_coeff]
    apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.mem_powerset] at ht
    have hprod : (∏ e ∈ t, C p * X ^ (if e ∈ A then 1 else 0)) * ∏ e ∈ E \ t, C (1 - p) =
        C (p ^ t.card * (1 - p) ^ (E \ t).card) * X ^ (t.filter (fun e => e ∈ A)).card := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, Finset.prod_pow_eq_pow_sum,
        Finset.sum_boole]
      simp only [C_mul, C_pow, Nat.cast_id]
      ring
    rw [hprod, coeff_C_mul_X_pow]
    have hf : t.filter (fun e => e ∈ A) = t.filter (fun e => v ∈ e) := by
      ext e
      simp only [Finset.mem_filter, hA]
      constructor
      · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, ht h1, h2⟩
    rw [hf, Finset.card_sdiff_of_subset ht, hEc]
    simp only [F]
    split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; omega) | simp
  have step3 : (∏ e ∈ E, (C p * X ^ (if e ∈ A then 1 else 0) + C (1 - p))) =
      (C p * X + C (1 - p)) ^ A.card := by
    rw [← Finset.prod_filter_mul_prod_filter_not E (fun e => e ∈ A)]
    have h1 : E.filter (fun e => e ∈ A) = A := by
      ext e; simp only [Finset.mem_filter, hA]; tauto
    have h2 : ∏ e ∈ E.filter (fun e => ¬ e ∈ A),
        (C p * X ^ (if e ∈ A then 1 else 0) + C (1 - p)) = 1 := by
      apply Finset.prod_eq_one
      intro e he
      rw [Finset.mem_filter] at he
      rw [if_neg he.2, pow_zero, mul_one, ← C_add]
      simp
    rw [h2, mul_one, h1]
    rw [Finset.prod_congr rfl (fun e he => by rw [if_pos he, pow_one]), Finset.prod_const]
  rw [step1, step2, step3, hAc]

end OMA.P03833

open scoped Classical in
open OMA.P03833 in
theorem OMA.solution : type_of% @OMA.S_mo_203833.main := by
  intro n p hn _ _
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hleaf : ∀ G : SimpleGraph (Fin (m + 2)), (OMA.S_mo_203833.leafCount G : ℝ) =
      ∑ v : Fin (m + 2), (if G.degree v = 1 then 1 else 0) := by
    intro G
    simp only [OMA.S_mo_203833.leafCount]
    rw [Finset.card_filter]
    push_cast
    rfl
  simp only [hleaf, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hv : ∀ v : Fin (m + 2), ∑ G : SimpleGraph (Fin (m + 2)),
      OMA.S_mo_203833.erProb (m + 2) p G * (if G.degree v = 1 then 1 else 0) =
      (m + 1) * p * (1 - p) ^ m := by
    intro v
    rw [vertex, (SimpleGraph.IsRegularOfDegree.top) v, Fintype.card_fin,
      show m + 2 - 1 = m + 1 by omega, coeff_one_pow]
  simp only [hv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring
