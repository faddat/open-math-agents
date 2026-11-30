import OMAReductions.R_Erdos101_erdos_101_R7_H2_R3_H2_R1_H3_R2
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R7.H2.R3.H2.R1.H3.R2.H1`

Each point lies on at most |W| lines of F (two distinct lines through p share no other point of W).
Every line of F meets Y 0, so the degrees over Y 0 sum to at least |F| >= eps |W|^2. Points of degree
below eps |W| / 2 contribute at most eps |W|^2 / 2, so the popular points P satisfy
|P| |W| >= eps |W|^2 / 2.
-/

namespace E101R7

open EuclideanGeometry
open scoped Classical

/-- At most `|W|` lines of `F` pass through a point: each such line contains another point of
`W`, and two distinct lines through `p` share no other point. -/
lemma deg_le (W : Finset (EuclideanSpace ℝ (Fin 2)))
    (F : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
    (hF : ∀ L ∈ F, L ∈ linesWithPointsFor 4 (W : Set (EuclideanSpace ℝ (Fin 2))))
    (p : EuclideanSpace ℝ (Fin 2)) :
    (F.filter (fun L => p ∈ L)).card ≤ W.card := by
  have hq : ∀ L ∈ F.filter (fun L => p ∈ L), ∃ q, q ∈ (L : Set _) ∩ (W : Set _) ∧ q ≠ p := by
    intro L hL
    have h4 := (hF L (Finset.mem_filter.mp hL).1).2
    exact Set.exists_ne_of_one_lt_ncard (by rw [h4]; norm_num) p
  choose g hg using hq
  let g' : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) := fun L =>
    if h : L ∈ F.filter (fun L => p ∈ L) then g L h else p
  apply Finset.card_le_card_of_injOn g'
  · intro L hL
    have hL' := Finset.mem_coe.mp hL
    simp only [g', dif_pos hL']
    exact (hg L hL').1.2
  · intro L1 hL1 L2 hL2 heq
    have hL1' := Finset.mem_coe.mp hL1
    have hL2' := Finset.mem_coe.mp hL2
    simp only [g', dif_pos hL1', dif_pos hL2'] at heq
    have key : ∀ q, q ∈ L1 → q ∈ L2 → q ≠ p → L1 = L2 := by
      intro q hq1 hq2 hqp
      have hp1 : p ∈ L1 := (Finset.mem_filter.mp hL1').2
      have hp2 : p ∈ L2 := (Finset.mem_filter.mp hL2').2
      obtain ⟨⟨a, -, b, -, hab, hL1eq⟩, -⟩ := hF L1 (Finset.mem_filter.mp hL1').1
      obtain ⟨⟨c, -, d, -, hcd, hL2eq⟩, -⟩ := hF L2 (Finset.mem_filter.mp hL2').1
      rw [← hL1eq] at hp1 hq1
      rw [← hL2eq] at hp2 hq2
      have e1 := affineSpan_pair_eq_of_mem_of_mem_of_ne hp1 hq1 hqp.symm
      have e2 := affineSpan_pair_eq_of_mem_of_mem_of_ne hp2 hq2 hqp.symm
      rw [← hL1eq, ← hL2eq, ← e1, ← e2]
    exact key (g L1 hL1') (hg L1 hL1').1.1 (by rw [heq]; exact (hg L2 hL2').1.1) (hg L1 hL1').2

end E101R7

open EuclideanGeometry in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R7_H2_R3_H2_R1_H3_R2.H1 := by
  intro ε hε W Y F f hYW _ hF hFcard
  set deg : EuclideanSpace ℝ (Fin 2) → ℕ := fun p => (F.filter (fun L => p ∈ L)).card with hdeg
  set P := (Y 0).filter (fun p => ε / 2 * (W.card : ℝ) ≤ (deg p : ℝ)) with hP
  refine ⟨P, Finset.filter_subset _ _, ?_, fun p hp => (Finset.mem_filter.mp hp).2⟩
  have hdeg_le : ∀ p, (deg p : ℝ) ≤ W.card := fun p => by
    exact_mod_cast E101R7.deg_le W F (fun L hL => (hF L hL).1) p
  -- incidence count
  have hsum : (F.card : ℝ) ≤ ∑ p ∈ Y 0, (deg p : ℝ) := by
    have : F.card ≤ ∑ p ∈ Y 0, deg p := by
      simp only [hdeg, Finset.card_filter]
      rw [Finset.sum_comm]
      rw [Finset.card_eq_sum_ones]
      apply Finset.sum_le_sum
      intro L hL
      obtain ⟨q, hq, hqL⟩ := (hF L hL).2 0
      exact le_trans (by simp [hqL]) (Finset.single_le_sum (f := fun p => if p ∈ L then 1 else 0)
        (fun _ _ => by positivity) hq)
    exact_mod_cast this
  have hsplit := Finset.sum_filter_add_sum_filter_not (Y 0)
    (fun p => ε / 2 * (W.card : ℝ) ≤ (deg p : ℝ)) (fun p => (deg p : ℝ))
  have hbig : ∑ p ∈ P, (deg p : ℝ) ≤ P.card * (W.card : ℝ) := by
    calc ∑ p ∈ P, (deg p : ℝ) ≤ ∑ _p ∈ P, (W.card : ℝ) := Finset.sum_le_sum (fun p _ => hdeg_le p)
      _ = P.card * (W.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hsmall : ∑ p ∈ (Y 0).filter (fun p => ¬ (ε / 2 * (W.card : ℝ) ≤ (deg p : ℝ))), (deg p : ℝ)
      ≤ (W.card : ℝ) * (ε / 2 * (W.card : ℝ)) := by
    calc _ ≤ ∑ p ∈ (Y 0).filter (fun p => ¬ (ε / 2 * (W.card : ℝ) ≤ (deg p : ℝ))),
          ε / 2 * (W.card : ℝ) :=
          Finset.sum_le_sum (fun p hp => le_of_lt (not_le.mp (Finset.mem_filter.mp hp).2))
      _ = (((Y 0).filter _).card : ℝ) * (ε / 2 * (W.card : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (W.card : ℝ) * (ε / 2 * (W.card : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast (Finset.card_le_card ((Finset.filter_subset _ _).trans (hYW 0)))
  have hW0 : (0:ℝ) ≤ W.card := Nat.cast_nonneg _
  rcases eq_or_lt_of_le hW0 with h0 | hpos
  · rw [← h0]; simp
  · have key : ε * (W.card : ℝ) ^ 2 ≤ P.card * (W.card : ℝ) + (W.card : ℝ) * (ε / 2 * (W.card : ℝ)) := by
      linarith
    have : ε / 2 * (W.card : ℝ) * W.card ≤ P.card * W.card := by nlinarith
    exact le_of_mul_le_mul_right this hpos
