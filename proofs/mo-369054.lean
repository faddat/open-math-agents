import OMAStatements.S_mo_369054
import Mathlib

namespace OMA.P_mo_369054

open Fin.NatCast

def E (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
  fun i j => (if i.val + 1 = j.val then 1 else 0) - (if i.val = m then 1 else 0)

def Cm (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := fun i j => if i ≤ j then 1 else 0

theorem CE (m : ℕ) : Cm (m + 1) * E m = -(Cm (m + 1)).transpose := by
  ext i j
  simp only [Matrix.mul_apply, Cm, E, mul_sub, Finset.sum_sub_distrib, Matrix.neg_apply,
    Matrix.transpose_apply]
  have h2 : ∑ x : Fin (m + 1), (if i ≤ x then (1 : ℤ) else 0) * (if x.val = m then 1 else 0) = 1 := by
    rw [Finset.sum_eq_single (Fin.last m)]
    · simp [Fin.le_last]
    · intro b _ hb
      have : b.val ≠ m := fun h => hb (Fin.ext (by simp [h]))
      simp [this]
    · simp
  rw [h2]
  rcases Nat.eq_zero_or_pos j.val with hj | hj
  · rw [Finset.sum_eq_zero]
    · have : j ≤ i := by rw [Fin.le_def]; omega
      simp [this]
    · intro x _
      have : x.val + 1 ≠ j.val := by omega
      simp [this]
  · rw [Finset.sum_eq_single (⟨j.val - 1, by omega⟩ : Fin (m + 1))]
    · have e1 : (j.val - 1) + 1 = j.val := by omega
      simp only [e1, if_true, mul_one]
      by_cases h : i.val ≤ j.val - 1
      · have h' : i ≤ (⟨j.val - 1, by omega⟩ : Fin (m + 1)) := by rw [Fin.le_def]; exact h
        have h'' : ¬ j ≤ i := by rw [Fin.le_def]; omega
        simp [h', h'']
      · have h' : ¬ i ≤ (⟨j.val - 1, by omega⟩ : Fin (m + 1)) := by rw [Fin.le_def]; exact h
        have h'' : j ≤ i := by rw [Fin.le_def]; omega
        simp [h', h'']
    · intro b _ hb
      have : b.val + 1 ≠ j.val := fun h => hb (Fin.ext (by simp; omega))
      simp [this]
    · simp

theorem det_Cm (n : ℕ) : (Cm n).det = 1 := by
  rw [Matrix.det_of_upperTriangular]
  · simp [Cm]
  · intro i j hij
    exact if_neg (not_le.mpr hij)

theorem M_eq (m : ℕ) : OMA.S_mo_369054.M (m + 1) = E m := by
  have hC : OMA.S_mo_369054.C (m + 1) = Cm (m + 1) := rfl
  unfold OMA.S_mo_369054.M
  rw [hC]
  have hu : IsUnit (Cm (m + 1)).det := by rw [det_Cm]; exact isUnit_one
  have h := CE m
  have : (Cm (m + 1)).transpose = -(Cm (m + 1) * E m) := by rw [h, neg_neg]
  rw [this, Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]

def ext (m : ℕ) (v : Fin (m + 1) → ℤ) (k : Fin (m + 2)) : ℤ :=
  if h : k.val < m + 1 then v ⟨k.val, h⟩ else -∑ i, v i

theorem mulE (m : ℕ) (v : Fin (m + 1) → ℤ) (i : Fin (m + 1)) :
    Matrix.mulVec (E m) v i = (if h : i.val < m then v ⟨i.val + 1, by omega⟩ else 0)
      - (if i.val = m then ∑ j, v j else 0) := by
  simp only [Matrix.mulVec, dotProduct, E, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · split_ifs with h
    · rw [Finset.sum_eq_single (⟨i.val + 1, by omega⟩ : Fin (m + 1))]
      · simp
      · intro b _ hb
        have : i.val + 1 ≠ b.val := fun e => hb (Fin.ext (by simp; omega))
        simp [this]
      · simp
    · apply Finset.sum_eq_zero
      intro x _
      have : i.val + 1 ≠ x.val := by omega
      simp [this]
  · split_ifs with h <;> simp

theorem shift (m : ℕ) (v : Fin (m + 1) → ℤ) (k : Fin (m + 2)) :
    ext m (Matrix.mulVec (E m) v) k = ext m v (k + 1) := by
  rcases lt_trichotomy k.val m with hk | hk | hk
  · have h1 : (k + 1).val = k.val + 1 := by rw [Fin.val_add_one_of_lt]; rw [Fin.lt_def]; simp; omega
    simp only [ext, h1, mulE]
    rw [dif_pos (by omega), dif_pos (by omega)]
    simp [hk, show k.val ≠ m by omega]
  · have h1 : (k + 1).val = k.val + 1 := by rw [Fin.val_add_one_of_lt]; rw [Fin.lt_def]; simp; omega
    simp only [ext, h1, mulE]
    rw [dif_pos (by omega), dif_neg (by omega)]
    simp [hk]
  · have hk' : k = Fin.last (m + 1) := Fin.ext (by simp; omega)
    subst hk'
    simp only [Fin.last_add_one, ext]
    rw [dif_neg (by simp), dif_pos (by simp)]
    have e3 : ∑ x : Fin (m + 1), (if x.val = m then ∑ j, v j else 0) = ∑ j, v j := by
      rw [Finset.sum_eq_single (Fin.last m)]
      · simp
      · intro b _ hb
        have : b.val ≠ m := fun h => hb (Fin.ext (by simp [h]))
        simp [this]
      · simp
    simp only [mulE, Finset.sum_sub_distrib]
    rw [e3]
    rw [Fin.sum_univ_castSucc (fun i : Fin (m + 1) => if h : i.val < m then v ⟨i.val + 1, by omega⟩ else 0)]
    rw [Fin.sum_univ_succ v]
    have hh : ∀ x : Fin m, v ⟨x.val + 1, by omega⟩ = v x.succ := fun x => rfl
    simp [hh]

theorem iter (m : ℕ) (k : ℕ) (v : Fin (m + 1) → ℤ) (j : Fin (m + 2)) :
    ext m (Matrix.mulVec (E m ^ k) v) j = ext m v (j + (k : Fin (m + 2))) := by
  induction k generalizing j with
  | zero => rw [pow_zero, Matrix.one_mulVec, Nat.cast_zero, add_zero]
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, shift, ih]
    congr 1
    rw [Nat.cast_succ, add_assoc, add_comm (1 : Fin (m + 2))]

theorem ext_inj (m : ℕ) (v w : Fin (m + 1) → ℤ) (h : ∀ j, ext m v j = ext m w j) : v = w := by
  funext i
  have := h (Fin.castSucc i)
  have hi : (Fin.castSucc i).val < m + 1 := i.isLt
  simp only [ext, dif_pos hi] at this
  exact this

end OMA.P_mo_369054

open Fin.NatCast OMA.P_mo_369054 in
theorem OMA.solution : type_of% @OMA.S_mo_369054.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [M_eq]
  constructor
  · rw [Matrix.ext_iff_mulVec]
    intro v
    rw [Matrix.one_mulVec]
    apply ext_inj
    intro j
    rw [iter]
    congr 1
    simp
  · intro k hk1 hk2 hE
    have h := iter m k (Pi.single 0 1) 0
    rw [hE, Matrix.one_mulVec, zero_add] at h
    have hkv : ((k : Fin (m + 2))).val = k := by rw [Fin.val_natCast]; exact Nat.mod_eq_of_lt (by omega)
    simp only [ext, hkv] at h
    rw [dif_pos (by simp)] at h
    by_cases hk : k < m + 1
    · rw [dif_pos hk] at h
      have : (⟨k, hk⟩ : Fin (m + 1)) ≠ 0 := by
        intro e; rw [Fin.ext_iff] at e; simp at e; omega
      simp [this] at h
    · rw [dif_neg hk] at h
      simp at h
