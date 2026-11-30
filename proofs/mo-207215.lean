import OMAStatements.S_mo_207215
import Mathlib

open OMA.S_mo_207215

namespace OMA_mo_207215

theorem bit01 {ι : Type*} (x : ι → Bool) (i : ι) : bit x i = 0 ∨ bit x i = 1 := by
  unfold bit; split_ifs <;> simp

theorem low_le {d : ℕ} {Λ : Finset (Sites d)} (U : Finset Λ) (f : Λ → ℝ) (x : Λ → Bool) :
    low U f ≤ block U f x := by
  unfold low block
  apply Real.exp_le_exp.mpr
  apply Finset.sum_le_sum
  intro i _
  rcases bit01 x i with h | h <;> rw [h] <;> simp

theorem le_high {d : ℕ} {Λ : Finset (Sites d)} (U : Finset Λ) (f : Λ → ℝ) (x : Λ → Bool) :
    block U f x ≤ high U f := by
  unfold high block
  apply Real.exp_le_exp.mpr
  apply Finset.sum_le_sum
  intro i _
  rcases bit01 x i with h | h <;> rw [h] <;> simp

theorem expand {ι : Type*} [Fintype ι] (p X Y : ι → ℝ) (hsum : ∑ x, p x = 1) (l m : ℝ) :
    ∑ x, p x * ((X x - l) * (Y x - m)) =
      ∑ x, p x * (X x * Y x) - l * ∑ x, p x * Y x - m * ∑ x, p x * X x + l * m := by
  have : ∑ x, p x * ((X x - l) * (Y x - m)) =
      ∑ x, (p x * (X x * Y x) - l * (p x * Y x) - m * (p x * X x) + l * m * p x) :=
    Finset.sum_congr rfl (fun x _ => by ring)
  rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hsum, mul_one]

end OMA_mo_207215

open OMA_mo_207215 in
theorem OMA.solution : type_of% @OMA.S_mo_207215.main := by
  intro d Λ p c C hp hsum _ _ _ f S
  dsimp only
  have hXY : ∀ x, block Finset.univ f x = block S f x * block (Finset.univ \ S) f x := by
    intro x
    simp only [block, ← Real.exp_add]
    congr 1
    rw [← Finset.sum_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.subset_univ S)]
  have hE : mean p (block Finset.univ f) =
      ∑ x, p x * (block S f x * block (Finset.univ \ S) f x) := by
    unfold mean; exact Finset.sum_congr rfl (fun x _ => by rw [hXY])
  have h1 := expand p (block S f) (block (Finset.univ \ S) f) hsum (low S f) (low (Finset.univ \ S) f)
  have h2 := expand p (block S f) (block (Finset.univ \ S) f) hsum (high S f) (high (Finset.univ \ S) f)
  have n1 : 0 ≤ ∑ x, p x * ((block S f x - low S f) *
      (block (Finset.univ \ S) f x - low (Finset.univ \ S) f)) :=
    Finset.sum_nonneg (fun x _ => mul_nonneg (hp x)
      (mul_nonneg (sub_nonneg.2 (low_le _ _ _)) (sub_nonneg.2 (low_le _ _ _))))
  have n2 : 0 ≤ ∑ x, p x * ((block S f x - high S f) *
      (block (Finset.univ \ S) f x - high (Finset.univ \ S) f)) :=
    Finset.sum_nonneg (fun x _ => mul_nonneg (hp x)
      (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (le_high _ _ _)) (sub_nonpos.2 (le_high _ _ _))))
  unfold mean at hE ⊢
  rw [hE]
  have key : mean p (block S f) * mean p (block (Finset.univ \ S) f) -
      ∑ x, p x * (block S f x * block (Finset.univ \ S) f x) ≤
      min ((mean p (block S f) - low S f) * (mean p (block (Finset.univ \ S) f) - low (Finset.univ \ S) f))
        ((high S f - mean p (block S f)) * (high (Finset.univ \ S) f - mean p (block (Finset.univ \ S) f))) := by
    unfold mean
    apply le_min <;> nlinarith
  unfold mean at key
  linarith
