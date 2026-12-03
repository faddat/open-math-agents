import OMAStatements.S_mo_198082
import Mathlib

theorem M198082sub {X : Type} [DecidableEq X] (f : Finset X → ℝ) (mf : Monotone f)
    (dr : ∀ A B : Finset X, A ⊆ B → ∀ x ∉ B, f (insert x B) - f B ≤ f (insert x A) - f A)
    (S : Finset X) (O : Finset X) :
    f (O ∪ S) - f S ≤ ∑ o ∈ O, (f (insert o S) - f S) := by
  induction O using Finset.induction_on with
  | empty => simp
  | @insert a O ha ih =>
    rw [Finset.sum_insert ha, Finset.insert_union]
    have key : f (insert a (O ∪ S)) - f (O ∪ S) ≤ f (insert a S) - f S := by
      by_cases hb : a ∈ O ∪ S
      · rw [Finset.insert_eq_of_mem hb, sub_self]
        have := mf (Finset.subset_insert a S)
        linarith
      · exact dr S (O ∪ S) Finset.subset_union_right a hb
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_198082.main := by
  intro X _ f mf dr S pick step best O k hk hc
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have stepIneq : ∀ i, f O - f (S (i + 1)) ≤ (1 - 1 / (k : ℝ)) * (f O - f (S i)) := by
    intro i
    have h1 := M198082sub f mf dr (S i) O
    have h2 : f O ≤ f (O ∪ S i) := mf Finset.subset_union_left
    have hM : 0 ≤ f (S (i + 1)) - f (S i) := by
      have := mf (show S i ⊆ S (i + 1) by rw [step i]; exact Finset.subset_insert _ _)
      linarith
    have h3 : ∑ o ∈ O, (f (insert o (S i)) - f (S i)) ≤
        O.card • (f (S (i + 1)) - f (S i)) :=
      Finset.sum_le_card_nsmul _ _ _ (fun o _ => best i o)
    rw [nsmul_eq_mul] at h3
    have h4 : (O.card : ℝ) * (f (S (i + 1)) - f (S i)) ≤ k * (f (S (i + 1)) - f (S i)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hM
    have h5 : f O - f (S i) ≤ k * (f (S (i + 1)) - f (S i)) := by linarith
    rw [sub_mul, one_mul, div_mul_eq_mul_div, one_mul, le_sub_iff_add_le, ← le_sub_iff_add_le',
      div_le_iff₀ hkR]
    linarith
  have hc0 : 0 ≤ 1 - 1 / (k : ℝ) := by
    rw [sub_nonneg, div_le_one hkR]; exact_mod_cast hk
  have part1 : ∀ i, f O - f (S i) ≤ (1 - 1 / (k : ℝ)) ^ i * (f O - f (S 0)) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      calc f O - f (S (i + 1)) ≤ (1 - 1 / (k : ℝ)) * (f O - f (S i)) := stepIneq i
        _ ≤ (1 - 1 / (k : ℝ)) * ((1 - 1 / (k : ℝ)) ^ i * (f O - f (S 0))) :=
          mul_le_mul_of_nonneg_left ih hc0
        _ = (1 - 1 / (k : ℝ)) ^ (i + 1) * (f O - f (S 0)) := by ring
  refine ⟨part1, fun h0 => ?_⟩
  have := part1 k
  rw [h0, sub_zero] at this
  linarith
