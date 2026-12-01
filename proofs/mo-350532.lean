import OMAStatements.S_mo_350532
import Mathlib

open PowerSeries

namespace OMA.P350532

open Classical in
noncomputable def g : PowerSeries ℚ :=
  PowerSeries.mk (fun n => if ∃ k : ℕ, n = 2 ^ k then (1 : ℚ) else 0)

open Classical in
lemma g_coeff (n : ℕ) : coeff n g = if ∃ k : ℕ, n = 2 ^ k then (1 : ℚ) else 0 := by
  simp [g]

lemma irrational (q p : Polynomial ℚ) (h : (q : PowerSeries ℚ) * g = (p : PowerSeries ℚ)) :
    q = 0 := by
  by_contra hq
  obtain ⟨k, hk⟩ : ∃ k : ℕ, q.natDegree + p.natDegree < 2 ^ k :=
    ⟨_, Nat.lt_two_pow_self⟩
  have h1 : coeff (2 ^ k + q.natDegree) ((q : PowerSeries ℚ) * g) =
      coeff (2 ^ k + q.natDegree) (p : PowerSeries ℚ) := by rw [h]
  rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)] at h1
  rw [coeff_mul, Finset.sum_eq_single (q.natDegree, 2 ^ k)] at h1
  · rw [Polynomial.coeff_coe, g_coeff, if_pos ⟨k, rfl⟩, mul_one] at h1
    exact hq (Polynomial.leadingCoeff_eq_zero.mp h1)
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    dsimp only at hij ⊢
    rw [Polynomial.coeff_coe, g_coeff]
    by_cases hi : q.natDegree < i
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi, zero_mul]
    · split_ifs with hj
      · exfalso
        obtain ⟨m, rfl⟩ := hj
        have hjne : 2 ^ m ≠ 2 ^ k := by
          intro e; apply hne; rw [e]; simp only [Prod.mk.injEq, and_true]; omega
        have hlt : 2 ^ k < 2 ^ m := by omega
        have hkm : k < m := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt
        have : 2 ^ (k + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hkm
        rw [pow_succ] at this
        omega
      · rw [mul_zero]
  · intro hn
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by dsimp only; omega)) hn

end OMA.P350532

open OMA.P350532 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_350532.main) := by
  intro H
  have hw := H ℚ 2 !![1, -g; 0, 0] ?_ ![g, 1] ?_
  · have := congrFun hw 1
    simp at this
  · intro v hv
    have h0 := congrFun hv 0
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
    have e : ((v 1 : Polynomial ℚ) : PowerSeries ℚ) * g = ((v 0 : Polynomial ℚ) : PowerSeries ℚ) := by
      linear_combination -h0
    have h1 := irrational _ _ e
    have h0' : v 0 = 0 := by
      rw [h1, Polynomial.coe_zero, zero_mul] at e
      exact_mod_cast e.symm
    funext i
    fin_cases i
    · exact h0'
    · exact h1
  · funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
