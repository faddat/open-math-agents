import OMAStatements.S_mo_293034
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_293034.main := by
  intro a b c n u v hn
  simp only
  set d : ℂ := (-a) ^ u with hd
  set e : ℂ := b * (-a) ^ v + c with he
  set f : ℂ[X] := X ^ n + C a with hf
  set g : ℂ[X] := X ^ (n * u + 1) + C b * X ^ (n * v) + C c with hg
  set h : ℂ[X] := C d * X + C e with hh
  have hfm : f.Monic := monic_X_pow_add_C a (by omega)
  have hfd : f.natDegree = n := natDegree_X_pow_add_C
  have hfc : f.coeff n = 1 := by rw [← hfd]; exact hfm.coeff_natDegree
  set N : ℕ := n * u + n * v + n + 1 with hN
  -- g - h is divisible by f
  have hdiv : f ∣ g - h := by
    have h1 : X ^ n - C (-a) ∣ (X ^ n) ^ u - C (-a) ^ u := sub_dvd_pow_sub_pow _ _ _
    have h2 : X ^ n - C (-a) ∣ (X ^ n) ^ v - C (-a) ^ v := sub_dvd_pow_sub_pow _ _ _
    have hf' : f = X ^ n - C (-a) := by rw [hf, map_neg, sub_neg_eq_add]
    rw [hf']
    have : g - h = X * ((X ^ n) ^ u - C (-a) ^ u) + C b * ((X ^ n) ^ v - C (-a) ^ v) := by
      rw [hg, hh, hd, he]
      simp only [map_add, map_mul, map_pow, ← pow_mul]
      ring
    rw [this]
    exact dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
  obtain ⟨p, hp⟩ := hdiv
  have hgN : g.natDegree ≤ N := by
    rw [hg]
    refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le ?_ ?_) ?_
    · rw [natDegree_X_pow]; omega
    · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; omega)
    · rw [natDegree_C]; omega
  have hhN : h.natDegree ≤ 1 := by
    rw [hh]
    refine natDegree_add_le_of_degree_le ?_ ?_
    · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X])
    · rw [natDegree_C]; omega
  have hpN : p.natDegree + n ≤ N := by
    by_cases hp0 : p = 0
    · rw [hp0, natDegree_zero]; omega
    · have hgh : (g - h).natDegree ≤ N := (natDegree_sub_le _ _).trans (max_le hgN (hhN.trans (by omega)))
      rw [hp, natDegree_mul hfm.ne_zero hp0, hfd] at hgh
      omega
  have hgeq : g = h + f * p := by rw [← hp]; ring
  have step1 : f.resultant g = f.resultant g n N := by
    show f.resultant g f.natDegree g.natDegree = _
    rw [hfd, show N = g.natDegree + (N - g.natDegree) by omega,
      resultant_add_right_deg (f := f) (g := g) (m := n) (n := g.natDegree) (N - g.natDegree) le_rfl,
      hfc, one_pow, one_mul]
  have step2 : f.resultant g n N = f.resultant h n 1 := by
    rw [hgeq, resultant_add_mul_right (f := f) (g := h) (p := p) (m := n) (n := N) hpN hfd.le,
      show N = 1 + (N - 1) by omega,
      resultant_add_right_deg (f := f) (g := h) (m := n) (n := 1) (N - 1) hhN, hfc, one_pow, one_mul]
  rw [step1, step2]
  by_cases hd0 : d = 0
  · have : h = C e := by rw [hh, hd0]; simp
    rw [this, show (1 : ℕ) = 0 + 1 from rfl,
      resultant_add_right_deg (f := f) (g := C e) (m := n) (n := 0) 1 (by simp), hfc,
      resultant_C_zero_right, hd0, zero_pow (by omega)]
    ring
  · have : h = C d * (X + C (e / d)) := by
      rw [hh, mul_add, ← C_mul, mul_div_cancel₀ _ hd0]
    rw [this, resultant_C_mul_right, resultant_X_add_C_right _ _ _ hfd.le, hf]
    simp only [eval_add, eval_pow, eval_X, eval_C, one_pow, mul_one]
    have h2 : ((-1 : ℂ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    have hq : d ^ n / d ^ n = 1 := div_self (pow_ne_zero _ hd0)
    rw [neg_pow (e / d), div_pow]
    linear_combination (((-1 : ℂ) ^ n) ^ 2 * e ^ n) * hq + e ^ n * h2
