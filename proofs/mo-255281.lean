import OMAStatements.S_mo_255281
import Mathlib

open Matrix in
theorem OMA.row_255281 {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : Sym2 V → ℝ) (ha : ∀ v ∉ G.edgeSet, a v = 0) (i : V) :
    (G.incMatrix ℝ *ᵥ a) i = ∑ j, a s(i, j) := by
  classical
  have h1 : (G.incMatrix ℝ *ᵥ a) i = ∑ e ∈ Finset.univ.filter (fun e : Sym2 V => i ∈ e), a e := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    rw [SimpleGraph.incMatrix_apply]
    by_cases he : e ∈ G.edgeSet
    · by_cases hi : i ∈ e
      · rw [Set.indicator_of_mem (by exact ⟨he, hi⟩), if_pos hi]; simp
      · rw [Set.indicator_of_notMem (by exact fun h => hi h.2), if_neg hi, zero_mul]
    · rw [ha e he, mul_zero]; split_ifs <;> rfl
  rw [h1]
  symm
  refine Finset.sum_bij (fun j _ => s(i, j)) (fun j _ => by simp) (fun j _ k _ h => ?_) (fun e he => ?_)
    (fun j _ => rfl)
  · exact Sym2.congr_right.mp h
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    exact ⟨Sym2.Mem.other he, Finset.mem_univ _, Sym2.other_spec he⟩

theorem OMA.solution : type_of% @OMA.S_mo_255281.main := by
  intro V _ _ G _
  classical
  refine ⟨{ toFun := fun a => ⟨fun i j => a.1 s(i, j), ?_, ?_, ?_, ?_⟩
            invFun := fun b => ⟨fun e => Sym2.lift ⟨fun i j => b.1 i j, fun i j => b.2.1 i j⟩ e, ?_, ?_⟩
            left_inv := ?_
            right_inv := ?_ }, fun a i j => rfl⟩
  · intro i j; show a.1 s(i, j) = a.1 s(j, i); rw [Sym2.eq_swap]
  · intro i j h; exact a.2.1 _ (by simpa using h)
  · intro i; show ∑ j, a.1 s(i, j) = 0; rw [← OMA.row_255281 G a.1 a.2.1 i, a.2.2]; rfl
  · intro j
    have := OMA.row_255281 G a.1 a.2.1 j
    rw [a.2.2] at this
    show ∑ i, a.1 s(i, j) = 0
    rw [show ∑ i, a.1 s(i, j) = ∑ i, a.1 s(j, i) from
      Finset.sum_congr rfl (fun i _ => by rw [Sym2.eq_swap]), ← this]
    rfl
  · intro e he
    induction e using Sym2.ind with
    | h i j => exact b.2.2.1 i j (by simpa using he)
  · have hsupp : ∀ v ∉ G.edgeSet, Sym2.lift ⟨fun i j => b.1 i j, fun i j => b.2.1 i j⟩ v = 0 := by
      intro e he
      induction e using Sym2.ind with
      | h i j => exact b.2.2.1 i j (by simpa using he)
    funext i
    rw [OMA.row_255281 G _ hsupp i]
    simp only [Sym2.lift_mk]
    exact b.2.2.2.1 i
  · intro a
    apply Subtype.ext
    funext e
    induction e using Sym2.ind with
    | h i j => rfl
  · intro b
    rfl
