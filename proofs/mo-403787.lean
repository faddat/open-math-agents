import OMAStatements.S_mo_403787
import Mathlib

theorem OMA.aux403787 {n : ℕ} (P Q : MvPolynomial (Fin n) ℂ) (h : P ^ 2 + Q ^ 2 = 1) :
    P = MvPolynomial.C (P.coeff 0) ∧ Q = MvPolynomial.C (Q.coeff 0) := by
  have hI : (MvPolynomial.C Complex.I : MvPolynomial (Fin n) ℂ) ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  have hUV : (P + MvPolynomial.C Complex.I * Q) * (P - MvPolynomial.C Complex.I * Q) = 1 := by
    linear_combination h - Q ^ 2 * hI
  obtain ⟨r, -, hr⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).1
    (⟨⟨_, _, hUV, by rw [mul_comm]; exact hUV⟩, rfl⟩ : IsUnit (P + MvPolynomial.C Complex.I * Q))
  obtain ⟨s, -, hs⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).1
    (⟨⟨_, _, by rw [mul_comm]; exact hUV, hUV⟩, rfl⟩ : IsUnit (P - MvPolynomial.C Complex.I * Q))
  have h2 : (MvPolynomial.C (1/2 : ℂ) : MvPolynomial (Fin n) ℂ) * 2 = 1 := by
    rw [← map_ofNat (MvPolynomial.C (σ := Fin n) (R := ℂ)) 2, ← map_mul]; norm_num
  have hP : P = MvPolynomial.C ((r + s) / 2) := by
    have e : MvPolynomial.C ((r + s) / 2) =
        (MvPolynomial.C (1/2 : ℂ) : MvPolynomial (Fin n) ℂ) * (MvPolynomial.C r + MvPolynomial.C s) := by
      rw [← map_add, ← map_mul]; ring_nf
    rw [e, ← hr, ← hs]
    linear_combination -P * h2
  have k : (MvPolynomial.C (1 / (2 * Complex.I)) : MvPolynomial (Fin n) ℂ) *
      (2 * MvPolynomial.C Complex.I) = 1 := by
    rw [← map_ofNat (MvPolynomial.C (σ := Fin n) (R := ℂ)) 2, ← map_mul, ← map_mul, ← map_one MvPolynomial.C]
    congr 1
    field_simp
  have hQ : Q = MvPolynomial.C ((r - s) / (2 * Complex.I)) := by
    have e : MvPolynomial.C ((r - s) / (2 * Complex.I)) =
        (MvPolynomial.C (1 / (2 * Complex.I)) : MvPolynomial (Fin n) ℂ) *
          (MvPolynomial.C r - MvPolynomial.C s) := by
      rw [← map_sub, ← map_mul]; ring_nf
    rw [e, ← hr, ← hs]
    linear_combination (-Q) * k
  constructor
  · rw [hP, MvPolynomial.coeff_zero_C]
  · rw [hQ, MvPolynomial.coeff_zero_C]

theorem OMA.real403787 {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (c : ℂ)
    (h : MvPolynomial.map (algebraMap ℝ ℂ) P = MvPolynomial.C c) :
    P = MvPolynomial.C (P.coeff 0) := by
  apply MvPolynomial.map_injective (algebraMap ℝ ℂ) (FaithfulSMul.algebraMap_injective ℝ ℂ)
  rw [MvPolynomial.map_C, h]
  congr 1
  have := congrArg (MvPolynomial.coeff 0) h
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero_C] at this
  exact this.symm

theorem OMA.solution : type_of% @OMA.S_mo_403787.main := by
  refine ⟨fun n p q h => OMA.aux403787 p q h, fun n p q h => ?_⟩
  have h' : (MvPolynomial.map (algebraMap ℝ ℂ) p) ^ 2 + (MvPolynomial.map (algebraMap ℝ ℂ) q) ^ 2 = 1 := by
    rw [← map_pow, ← map_pow, ← map_add, h, map_one]
  obtain ⟨hp, hq⟩ := OMA.aux403787 _ _ h'
  exact ⟨OMA.real403787 p _ hp, OMA.real403787 q _ hq⟩
