import OMAStatements.S_mo_376942
import Mathlib

namespace OMA.P76942

open OMA.S_mo_376942

theorem minor_zero (y : ℕ → ℝ) (s : ℕ) : minor y s 0 = 1 := by
  simp [minor]

theorem minor_one (y : ℕ → ℝ) (s : ℕ) : minor y s 1 = 1 := by
  simp [minor, T]

theorem minor_rec (y : ℕ → ℝ) (s k : ℕ) :
    minor y s (k + 2) = minor y s (k + 1) - y (s + k) * minor y s k := by
  unfold minor
  rw [Matrix.det_succ_row _ (Fin.last (k + 1))]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have hz : ∀ i : Fin k, (-1 : ℝ) ^ ((Fin.last (k + 1) : ℕ) + ((i.castSucc.castSucc : Fin (k+2)) : ℕ)) *
      (T y).submatrix (fun i : Fin (k + 2) => s + (i : ℕ)) (fun i : Fin (k + 2) => s + (i : ℕ))
        (Fin.last (k + 1)) i.castSucc.castSucc *
      Matrix.det (((T y).submatrix (fun i : Fin (k + 2) => s + (i : ℕ))
        (fun i : Fin (k + 2) => s + (i : ℕ))).submatrix
        (Fin.last (k + 1)).succAbove (i.castSucc.castSucc).succAbove) = 0 := by
    intro i
    have : (T y) (s + (k + 1)) (s + (i : ℕ)) = 0 := by
      have hi := i.isLt
      simp only [T]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    simp [Matrix.submatrix_apply, this]
  simp only [hz, Finset.sum_const_zero, zero_add]
  have e1 : ((T y).submatrix (fun i : Fin (k + 2) => s + (i : ℕ))
      (fun i : Fin (k + 2) => s + (i : ℕ))).submatrix (Fin.last (k + 1)).succAbove
      (Fin.last (k + 1)).succAbove =
      (T y).submatrix (fun i : Fin (k + 1) => s + (i : ℕ)) (fun i : Fin (k + 1) => s + (i : ℕ)) := by
    ext i j
    simp [Fin.succAbove_last]
  have e2 : (T y) (s + (k + 1)) (s + (k + 1)) = 1 := by simp [T]
  have e3 : (T y) (s + (k + 1)) (s + k) = 1 := by
    simp only [T]; rw [if_neg (by omega), if_pos (by omega)]
  set M' := ((T y).submatrix (fun i : Fin (k + 2) => s + (i : ℕ))
      (fun i : Fin (k + 2) => s + (i : ℕ))).submatrix (Fin.last (k + 1)).succAbove
      ((Fin.last k).castSucc).succAbove with hM'
  have hM : M'.det = y (s + k) * ((T y).submatrix (fun i : Fin k => s + (i : ℕ))
      (fun i : Fin k => s + (i : ℕ))).det := by
    rw [Matrix.det_succ_column M' (Fin.last k), Fin.sum_univ_castSucc]
    have hz2 : ∀ i : Fin k, (-1 : ℝ) ^ ((i.castSucc : Fin (k+1)) + (Fin.last k : ℕ)) *
        M' i.castSucc (Fin.last k) *
        (M'.submatrix (i.castSucc).succAbove (Fin.last k).succAbove).det = 0 := by
      intro i
      have : M' i.castSucc (Fin.last k) = 0 := by
        rw [hM']
        simp only [Matrix.submatrix_apply, Fin.succAbove_last]
        have hi := i.isLt
        have h1 : (((Fin.last k).castSucc.succAbove (Fin.last k)) : ℕ) = k + 1 := by
          simp [Fin.succAbove, Fin.lt_def]
        simp only [T, Fin.coe_castSucc, h1]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      simp [this]
    simp only [hz2, Finset.sum_const_zero, zero_add]
    have h4 : M' (Fin.last k) (Fin.last k) = y (s + k) := by
      rw [hM']
      simp only [Matrix.submatrix_apply, Fin.succAbove_last]
      have h1 : (((Fin.last k).castSucc.succAbove (Fin.last k)) : ℕ) = k + 1 := by
        simp [Fin.succAbove, Fin.lt_def]
      simp only [T, Fin.coe_castSucc, h1, Fin.val_last]
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    have h5 : M'.submatrix (Fin.last k).succAbove (Fin.last k).succAbove =
        (T y).submatrix (fun i : Fin k => s + (i : ℕ)) (fun i : Fin k => s + (i : ℕ)) := by
      ext i j
      rw [hM']
      simp only [Matrix.submatrix_apply, Fin.succAbove_last]
      have h1 : (((Fin.last k).castSucc.succAbove j.castSucc) : ℕ) = j := by
        simp [Fin.succAbove, Fin.lt_def]
      simp only [Fin.coe_castSucc, h1]
    rw [h4, h5]
    simp
  rw [e1]
  simp only [Matrix.submatrix_apply, Fin.val_last, Fin.val_castSucc, e2, e3, hM]
  have p1 : (-1 : ℝ) ^ (k + 1 + k) = -1 := by
    rw [show k + 1 + k = 2 * k + 1 by ring, pow_succ, pow_mul]; simp
  have p2 : (-1 : ℝ) ^ (k + 1 + (k + 1)) = 1 := by
    rw [show k + 1 + (k + 1) = 2 * (k + 1) by ring, pow_mul]; simp
  rw [p1, p2]
  ring

end OMA.P76942

open OMA.S_mo_376942 OMA.P76942 in
theorem OMA.solution : type_of% @OMA.S_mo_376942.main := by
  intro y hy
  constructor
  · intro hA
    have hA' : ∀ j, 0 < minor y 1 j := by
      intro j
      rcases Nat.eq_zero_or_pos j with h | h
      · rw [h, minor_zero]; norm_num
      · exact hA j h
    intro m n hm hmn
    rcases Nat.lt_or_ge m 2 with h2 | h2
    · obtain rfl : m = 1 := by omega
      exact hA' _
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
    have ha : ∀ k, minor y 1 (j + 1 + (k + 2)) =
        minor y 1 (j + 1 + (k + 1)) - y (j + 2 + k) * minor y 1 (j + 1 + k) := by
      intro k
      have := minor_rec y 1 (j + 1 + k)
      rw [show j + 1 + (k + 2) = j + 1 + k + 2 by ring, show j + 1 + (k + 1) = j + 1 + k + 1 by ring,
        this, show 1 + (j + 1 + k) = j + 2 + k by ring]
    have hW : ∀ k, 0 < minor y (j + 2) (k + 1) * minor y 1 (j + 1 + k) -
        minor y (j + 2) k * minor y 1 (j + 1 + (k + 1)) := by
      intro k
      induction k with
      | zero =>
        rw [minor_one, minor_zero, show j + 1 + (0 + 1) = j + 2 by ring, minor_rec,
          show j + 1 + 0 = j + 1 by ring, show 1 + j = j + 1 by ring]
        have := hA' j
        have := hy (j + 1) (by omega)
        nlinarith
      | succ k ih =>
        rw [ha k, minor_rec y (j + 2) k]
        have := hy (j + 2 + k) (by omega)
        have e : (minor y (j + 2) (k + 1) - y (j + 2 + k) * minor y (j + 2) k) *
            minor y 1 (j + 1 + (k + 1)) -
            minor y (j + 2) (k + 1) * (minor y 1 (j + 1 + (k + 1)) -
              y (j + 2 + k) * minor y 1 (j + 1 + k)) =
            y (j + 2 + k) * (minor y (j + 2) (k + 1) * minor y 1 (j + 1 + k) -
              minor y (j + 2) k * minor y 1 (j + 1 + (k + 1))) := by ring
        rw [e]
        exact mul_pos this ih
    have hb : ∀ k, 0 < minor y (j + 2) k := by
      intro k
      induction k with
      | zero => rw [minor_zero]; norm_num
      | succ k ih =>
        have h1 := hW k
        have h2 := hA' (j + 1 + k)
        have h3 := hA' (j + 1 + (k + 1))
        by_contra hc
        push Not at hc
        nlinarith [mul_pos ih h3, mul_nonpos_of_nonpos_of_nonneg hc h2.le]
    exact hb _
  · intro h n hn
    have := h 1 n le_rfl hn
    rwa [Nat.sub_add_cancel hn] at this
