import OMAStatements.S_mo_212134
import Mathlib

namespace X212134

open OMA.S_mo_212134

open Classical in
lemma prod_eq (m n p : ℕ) (σ : Equiv.Perm (Cell m n)) :
    (∏ i, moveMatrix m n p (σ i) i) = if Admissible σ then 1 else 0 := by
  unfold moveMatrix Admissible
  rw [Finset.prod_boole]
  simp

lemma card_support_even {m n : ℕ} (σ : Equiv.Perm (Cell m n)) (h : Admissible σ) :
    Even σ.support.card := by
  classical
  let c : Cell m n → ℕ := fun v => (v.1.val + v.2.val) % 2
  have hc : ∀ v ∈ σ.support, c (σ v) ≠ c v := by
    intro v hv
    rw [Equiv.Perm.mem_support] at hv
    rcases h v with h1 | h1
    · exact absurd h1 hv
    · simp only [c]
      rcases h1 with ⟨e1, e2 | e2⟩ | ⟨e1, e2 | e2⟩ <;> rw [e1] <;> omega
  have hB := Finset.card_le_card_of_injOn σ
    (s := σ.support.filter (fun v => c v = 0)) (t := σ.support.filter (fun v => ¬ c v = 0))
    (by
      intro v hv
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hv ⊢
      refine ⟨Equiv.Perm.apply_mem_support.mpr hv.1, ?_⟩
      have := hc v hv.1; omega)
    (σ.injective.injOn)
  have hW := Finset.card_le_card_of_injOn σ
    (s := σ.support.filter (fun v => ¬ c v = 0)) (t := σ.support.filter (fun v => c v = 0))
    (by
      intro v hv
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hv ⊢
      refine ⟨Equiv.Perm.apply_mem_support.mpr hv.1, ?_⟩
      have := hc v hv.1
      have : c v < 2 := Nat.mod_lt _ (by norm_num)
      have : c (σ v) < 2 := Nat.mod_lt _ (by norm_num)
      omega)
    (σ.injective.injOn)
  have := Finset.card_filter_add_card_filter_not (s := σ.support) (fun v => c v = 0)
  exact ⟨(σ.support.filter (fun v => c v = 0)).card, by omega⟩


lemma sign_adm {m n : ℕ} (σ : Equiv.Perm (Cell m n)) (h : Admissible σ) :
    Equiv.Perm.sign σ = (-1) ^ σ.cycleFactorsFinset.card := by
  classical
  rw [Equiv.Perm.sign_of_cycleType, Equiv.Perm.sum_cycleType, Equiv.Perm.cycleType_def,
    Multiset.card_map]
  obtain ⟨k, hk⟩ := card_support_even σ h
  rw [hk, pow_add, ← two_mul, pow_mul]
  simp

theorem mainT : ∀ m n p : ℕ, 0 < m → 0 < n → p.Prime →
    (Function.Surjective (moveMatrix m n p).mulVec ↔ ¬ p ∣ coloredTilingCount m n p) := by
  intro m n p _ _ hp
  have := Fact.mk hp
  have hdet : (moveMatrix m n p).det = (coloredTilingCount m n p : ZMod p) := by
    classical
    rw [Matrix.det_apply]
    unfold coloredTilingCount
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    rw [prod_eq]
    split_ifs with h1
    · rw [sign_adm σ h1, Units.smul_def, zsmul_eq_mul, mul_one, Nat.cast_pow,
        Nat.cast_sub hp.one_le, ZMod.natCast_self, zero_sub]
      push_cast
      ring
    · simp
  rw [Matrix.mulVec_surjective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hdet,
    Ne, ZMod.natCast_eq_zero_iff]

end X212134

theorem OMA.solution : type_of% @OMA.S_mo_212134.main := X212134.mainT
