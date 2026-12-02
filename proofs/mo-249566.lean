import OMAStatements.S_mo_249566
import Mathlib

open OMA.S_mo_249566

private lemma part1 (x y F G : ℝ) (hx : 0 < x) (hy : 0 < y) (hF : 0 < F) (hG : 0 < G) :
    ((F ^ 2 = x ^ 2 * (2 * F + G) ∧ G ^ 2 = y ^ 2 * G) ↔ (G = y ^ 2 ∧ F = fSol (x, y))) := by
  have hs0 : 0 ≤ x ^ 2 + y ^ 2 := by positivity
  set s := Real.sqrt (x ^ 2 + y ^ 2) with hsdef
  have hs : s ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt hs0
  have hsnn : 0 ≤ s := Real.sqrt_nonneg _
  have hxs : x < s := by nlinarith
  show _ ↔ (G = y ^ 2 ∧ F = x * (x + s))
  constructor
  · rintro ⟨h1, h2⟩
    have hGy : G = y ^ 2 := by
      have : G * (G - y ^ 2) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · linarith
    refine ⟨hGy, ?_⟩
    subst hGy
    have hprod : (F - x * (x + s)) * (F - x ^ 2 + x * s) = 0 := by
      linear_combination h1 - x ^ 2 * hs
    have hpos : 0 < F - x ^ 2 + x * s := by nlinarith
    rcases mul_eq_zero.mp hprod with h | h
    · linarith
    · linarith
  · rintro ⟨hGy, hFx⟩
    subst hGy hFx
    constructor
    · linear_combination x ^ 2 * hs
    · ring

theorem OMA.solution : type_of% @OMA.S_mo_249566.main := by
  refine ⟨part1, ?_⟩
  intro hq
  have hc := hq 45
  have hP1 : ((7 / 2 : ℝ), (35 / 4 : ℝ)) ∈
      {p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) | (45 : ℝ) ≤ fSol p} := by
    refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
    show (45 : ℝ) ≤ 7 / 2 * (7 / 2 + Real.sqrt ((7 / 2) ^ 2 + (35 / 4) ^ 2))
    have : (75 / 8 : ℝ) ≤ Real.sqrt ((7 / 2) ^ 2 + (35 / 4) ^ 2) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    nlinarith
  have hP2 : ((19 / 4 : ℝ), (1 / 4 : ℝ)) ∈
      {p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ) | (45 : ℝ) ≤ fSol p} := by
    refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
    show (45 : ℝ) ≤ 19 / 4 * (19 / 4 + Real.sqrt ((19 / 4) ^ 2 + (1 / 4) ^ 2))
    have : (473 / 100 : ℝ) ≤ Real.sqrt ((19 / 4) ^ 2 + (1 / 4) ^ 2) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    nlinarith
  have hM := hc hP1 hP2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have hmid : (1 / 2 : ℝ) • ((7 / 2 : ℝ), (35 / 4 : ℝ)) + (1 / 2 : ℝ) • ((19 / 4 : ℝ), (1 / 4 : ℝ)) =
      ((33 / 8 : ℝ), (9 / 2 : ℝ)) := by
    ext <;> simp <;> norm_num
  rw [hmid] at hM
  have h45 : (45 : ℝ) ≤ 33 / 8 * (33 / 8 + Real.sqrt ((33 / 8) ^ 2 + (9 / 2) ^ 2)) := hM.2
  have : Real.sqrt ((33 / 8) ^ 2 + (9 / 2) ^ 2) ≤ 62 / 10 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  nlinarith
