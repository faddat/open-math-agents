import OMAStatements.S_arxiv_2201_02019
import Mathlib

open OMA.S_arxiv_2201_02019

lemma key_aux (k J I : ℤ) (hk : 1 ≤ k) (h : (2 * k + 1) * J = k * I) :
    ∃ m, J = k * m ∧ I = (2 * k + 1) * m := by
  have hd : k ∣ J := by
    have h1 : k ∣ (2 * k + 1) * J := ⟨I, h⟩
    have h2 : (2 * k + 1) * J = k * (2 * J) + J := by ring
    rw [h2] at h1
    exact (dvd_add_right (dvd_mul_right k _)).1 h1
  obtain ⟨m, rfl⟩ := hd
  refine ⟨m, rfl, ?_⟩
  have h3 : k * ((2 * k + 1) * m) = k * I := by rw [← h]; ring
  exact (mul_left_cancel₀ (by omega) h3).symm

lemma eq_aux (k i₁ j₁ i₂ j₂ : ℕ) (hk : 1 ≤ k) (h : p k i₁ j₁ = p k i₂ j₂) :
    ∃ m : ℤ, (j₁ : ℤ) - j₂ = k * m ∧ (i₁ : ℤ) - i₂ = (2 * k + 1) * m := by
  simp only [p] at h
  exact key_aux (k : ℤ) ((j₁ : ℤ) - j₂) ((i₁ : ℤ) - i₂) (by exact_mod_cast hk) (by linarith)

theorem OMA.solution : type_of% @OMA.S_arxiv_2201_02019.main := by
  intro k hk
  have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
  constructor
  · intro i₁ j₁ i₂ j₂ h1 h2 h3 h4 h5 h6
    constructor
    · intro h
      obtain ⟨m, hJ, hI⟩ := eq_aux k i₁ j₁ i₂ j₂ hk h
      have hm : m = 0 := by
        rcases lt_trichotomy m 0 with hm | hm | hm
        · have : (k : ℤ) * m ≤ -k := by nlinarith
          omega
        · exact hm
        · have : (k : ℤ) * m ≥ k := by nlinarith
          omega
      subst hm
      constructor <;> omega
    · rintro ⟨rfl, rfl⟩; rfl
  · intro i₁ j₁ i₂ j₂ h1 h2 h3 h4 h5 h6 h7
    constructor
    · intro h
      obtain ⟨m, hJ, hI⟩ := eq_aux k i₁ j₁ i₂ j₂ hk h
      rcases lt_trichotomy m 0 with hm | hm | hm
      · have : (2 * (k : ℤ) + 1) * m ≤ -(2 * k + 1) := by nlinarith
        omega
      · subst hm
        left; constructor <;> omega
      · rcases (show m = 1 ∨ 2 ≤ m by omega) with hm1 | hm2
        · subst hm1
          right
          have hj1 : j₁ = k + 1 := by omega
          have hj2 : j₂ = 1 := by omega
          rcases (show i₂ = 0 ∨ i₂ = 1 by omega) with hi | hi
          · left; refine ⟨by omega, hi, hj1, hj2⟩
          · right; refine ⟨by omega, hi, hj1, hj2⟩
        · have : (k : ℤ) * m ≥ 2 * k := by nlinarith
          omega
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩)
      · rfl
      · simp only [p]; push_cast; ring
      · simp only [p]; push_cast; ring
