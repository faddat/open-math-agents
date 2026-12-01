import OMAStatements.S_mo_442830
import Mathlib

namespace OMA.P442830

noncomputable def e (s : ℝ) : ℂ := Complex.exp (-Complex.I * (s : ℂ) ^ 2 / 2)

noncomputable def H (r : ℝ) : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ => (r : ℂ)

noncomputable def U (s : ℝ) : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ => e s

lemma star_e_mul (s : ℝ) : (starRingEnd ℂ) (e s) * e s = 1 := by
  unfold e
  rw [← Complex.exp_conj, ← Complex.exp_add]
  have : (starRingEnd ℂ) (-Complex.I * (s : ℂ) ^ 2 / 2) + -Complex.I * (s : ℂ) ^ 2 / 2 = 0 := by
    rw [map_div₀, map_mul, map_neg, Complex.conj_I, map_pow, Complex.conj_ofReal, map_ofNat]
    ring
  rw [this, Complex.exp_zero]

lemma e_mul_star (s : ℝ) : e s * (starRingEnd ℂ) (e s) = 1 := by
  rw [mul_comm]; exact star_e_mul s

lemma hasDeriv_e (r : ℝ) : HasDerivAt e (-Complex.I * ((r : ℂ) * e r)) r := by
  have h1 := (((hasDerivAt_pow 2 (r : ℂ)).const_mul (-Complex.I)).div_const 2).cexp
  have h2 := h1.comp_ofReal
  show HasDerivAt (fun s : ℝ => Complex.exp (-Complex.I * (s : ℂ) ^ 2 / 2)) _ r
  refine h2.congr_deriv ?_
  unfold e
  push_cast
  ring

end OMA.P442830

open OMA.P442830 in
theorem OMA.solution : type_of% @OMA.S_mo_442830.main := by
  intro h
  have hH : ∀ r : ℝ, (H r).IsHermitian := by
    intro r
    ext i j
    simp [H, Matrix.conjTranspose_apply, Complex.conj_ofReal]
  have hU : ∀ t ∈ (Set.univ : Set ℝ), (U t).conjTranspose * U t = 1 ∧
      U t * (U t).conjTranspose = 1 := by
    intro t _
    constructor
    · ext i j
      fin_cases i; fin_cases j
      simp [U, Matrix.mul_apply, Matrix.conjTranspose_apply, star_e_mul]
    · ext i j
      fin_cases i; fin_cases j
      simp [U, Matrix.mul_apply, Matrix.conjTranspose_apply, e_mul_star]
  have hU0 : U 0 = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [U, e]
  have hD : ∀ t ∈ (Set.univ : Set ℝ), ∀ r ∈ Set.uIcc (0 : ℝ) t, ∀ i j : Fin 1,
      HasDerivWithinAt (fun s : ℝ => U s i j) (-Complex.I * (H r * U r) i j)
        (Set.uIcc (0 : ℝ) t) r := by
    intro t _ r _ i j
    fin_cases i; fin_cases j
    simp only [U, H, Matrix.of_apply, Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton]
    exact (hasDeriv_e r).hasDerivWithinAt
  obtain ⟨_, hcomp⟩ := h 1 Set.univ H U (Set.mem_univ 0) hH hU hU0 hD
  have h11 := hcomp 1 (Set.mem_univ _) 1 (Set.mem_univ _) (Set.mem_univ _)
  have h00 := congrFun (congrFun h11 0) 0
  simp only [U, Matrix.of_apply, Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton, e] at h00
  rw [← Complex.exp_add] at h00
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h00
  have hC : (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) = -Complex.I := by
    have e1 : (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
        -Complex.I * (((1 : ℝ) + 1 : ℝ) : ℂ) ^ 2 / 2 -
          (-Complex.I * ((1 : ℝ) : ℂ) ^ 2 / 2 + -Complex.I * ((1 : ℝ) : ℂ) ^ 2 / 2) := by
      rw [hn]; ring
    rw [e1]; push_cast; ring
  have him := congrArg Complex.im hC
  simp at him
  have hpi := Real.pi_gt_three
  rcases lt_trichotomy n 0 with hn0 | hn0 | hn0
  · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn0
    nlinarith
  · subst hn0; simp at him
  · have : (1 : ℝ) ≤ n := by exact_mod_cast hn0
    nlinarith
