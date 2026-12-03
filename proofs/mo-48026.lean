import OMAStatements.S_mo_48026
import Mathlib

theorem OMA.m48_explt (x : ℝ) (hx : x < 0) : Real.exp x < 1 := by
  have := Real.exp_lt_exp.mpr hx
  rwa [Real.exp_zero] at this

open Real OMA.S_mo_48026 in
theorem OMA.m48_term_anti (c : ℝ) (hc : 0 < c) {u v : ℝ} (hu : 0 < u) (huv : u < v) :
    c / (exp (c * v) - 1) < c / (exp (c * u) - 1) := by
  have h1 : 0 < exp (c * u) - 1 := by
    have : 1 < exp (c * u) := Real.one_lt_exp_iff.mpr (by positivity)
    linarith
  apply div_lt_div_of_pos_left hc h1
  have : exp (c * u) < exp (c * v) := Real.exp_lt_exp.mpr (by nlinarith)
  linarith

open Real OMA.S_mo_48026 in
theorem OMA.m48_odds_anti {k : ℕ} (b : Fin k → ℝ) (hb : ∀ j, 0 < b j) (hk : 0 < k)
    {u v : ℝ} (hu : 0 < u) (huv : u < v) : odds b v < odds b u := by
  unfold odds
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    (fun j _ => OMA.m48_term_anti (b j) (hb j) hu huv)

open Real OMA.S_mo_48026 in
theorem OMA.m48_deriv {k : ℕ} (b : Fin k → ℝ) (hb : ∀ j, 0 < b j) (A u : ℝ) (hu : 0 < u) :
    HasDerivAt (fun u => -A * u + ∑ j, Real.log (1 - Real.exp (-(b j) * u))) (-A + odds b u) u := by
  have hj : ∀ j ∈ (Finset.univ : Finset (Fin k)), HasDerivAt (fun u => Real.log (1 - Real.exp (-(b j) * u)))
      (b j / (Real.exp (b j * u) - 1)) u := by
    intro j _
    have hbu : 0 < b j * u := mul_pos (hb j) hu
    have e1 : Real.exp (-(b j) * u) < 1 := OMA.m48_explt _ (by nlinarith [hb j])
    have e2 : 1 < Real.exp (b j * u) := Real.one_lt_exp_iff.mpr hbu
    have h := (((hasDerivAt_id' u).const_mul (-(b j))).exp.const_sub 1).log (by linarith)
    refine h.congr_deriv ?_
    have : Real.exp (-(b j) * u) * Real.exp (b j * u) = 1 := by
      rw [← Real.exp_add, show -(b j) * u + b j * u = 0 by ring, Real.exp_zero]
    have e3 : Real.exp (b j * u) - 1 ≠ 0 := by linarith
    have e4 : 1 - Real.exp (-(b j) * u) ≠ 0 := by linarith
    simp only [mul_one]
    rw [div_eq_div_iff e4 e3]
    linear_combination (b j) * this
  have := ((hasDerivAt_id' u).const_mul (-A)).add (HasDerivAt.fun_sum hj)
  refine this.congr_deriv ?_
  unfold odds
  ring

open Real OMA.S_mo_48026 in
theorem OMA.m48_lik {m k : ℕ} (a : Fin m → ℝ) (b : Fin k → ℝ) (hb : ∀ j, 0 < b j) (t : ℝ) (ht : 0 < t) :
    likelihood a b t = Real.exp (-(∑ i, a i) * t⁻¹ + ∑ j, Real.log (1 - Real.exp (-(b j) * t⁻¹))) := by
  unfold likelihood
  have hpos : ∀ j, 0 < 1 - Real.exp (-(b j) * t⁻¹) := by
    intro j
    have : Real.exp (-(b j) * t⁻¹) < 1 := by
      apply OMA.m48_explt
      have := hb j
      have : 0 < t⁻¹ := inv_pos.mpr ht
      nlinarith
    linarith
  have h1 : (∏ i, Real.exp (-a i / t)) = Real.exp (-(∑ i, a i) * t⁻¹) := by
    rw [← Real.exp_sum]
    congr 1
    rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have h2 : (∏ j, (1 - Real.exp (-b j / t))) = Real.exp (∑ j, Real.log (1 - Real.exp (-(b j) * t⁻¹))) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    rw [Real.exp_log (hpos j), div_eq_mul_inv]
  rw [h1, h2, Real.exp_add]

open Real OMA.S_mo_48026 in
theorem OMA.m48_root {k : ℕ} (b : Fin k → ℝ) (hb : ∀ j, 0 < b j) (hk : 0 < k) (A : ℝ) (hA : 0 < A) :
    ∃ u, 0 < u ∧ odds b u = A := by
  set b0 := b ⟨0, hk⟩
  have hb0 : 0 < b0 := hb _
  set u1 := min (1 / (2 * b0)) (1 / (4 * A)) with hu1
  have hu1p : 0 < u1 := lt_min (by positivity) (by positivity)
  set u2 := 2 * k / A + u1
  have hkpos0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hu12 : u1 < u2 := by
    have : 0 < 2 * (k : ℝ) / A := by positivity
    linarith
  have hcont : ContinuousOn (odds b) (Set.Icc u1 u2) := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hu1p hx.1
    apply ContinuousAt.continuousWithinAt
    unfold odds
    show Filter.Tendsto _ _ _
    apply tendsto_finset_sum
    intro j _
    apply ContinuousAt.div continuousAt_const (by fun_prop)
    have : 1 < Real.exp (b j * x) := Real.one_lt_exp_iff.mpr (mul_pos (hb j) hx0)
    linarith
  -- odds at u1 is large
  have hlow : A ≤ odds b u1 := by
    have hterm : b0 / (Real.exp (b0 * u1) - 1) ≤ odds b u1 := by
      unfold odds
      exact Finset.single_le_sum (f := fun j => b j / (Real.exp (b j * u1) - 1))
        (fun j _ => by
          have : 1 < Real.exp (b j * u1) := Real.one_lt_exp_iff.mpr (mul_pos (hb j) hu1p)
          exact div_nonneg (hb j).le (by linarith)) (Finset.mem_univ _)
    have hx : 0 < b0 * u1 := mul_pos hb0 hu1p
    have hx2 : b0 * u1 ≤ 1 / 2 := by
      have : u1 ≤ 1 / (2 * b0) := min_le_left _ _
      calc b0 * u1 ≤ b0 * (1 / (2 * b0)) := by gcongr
        _ = 1 / 2 := by field_simp
    have hexp := Real.exp_bound_div_one_sub_of_interval' hx (by linarith)
    have hden : Real.exp (b0 * u1) - 1 < 2 * (b0 * u1) := by
      have h1 : 1 / (1 - b0 * u1) ≤ 1 + 2 * (b0 * u1) := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      linarith
    have hpos : 0 < Real.exp (b0 * u1) - 1 := by
      have : 1 < Real.exp (b0 * u1) := Real.one_lt_exp_iff.mpr hx
      linarith
    have hA4 : u1 ≤ 1 / (4 * A) := min_le_right _ _
    have : A ≤ b0 / (Real.exp (b0 * u1) - 1) := by
      rw [le_div_iff₀ hpos]
      have : A * (2 * (b0 * u1)) ≤ b0 / 2 := by
        have : A * u1 ≤ 1 / 4 := by
          calc A * u1 ≤ A * (1 / (4 * A)) := by gcongr
            _ = 1 / 4 := by field_simp
        nlinarith
      nlinarith
    linarith
  -- odds at u2 is small
  have hhigh : odds b u2 ≤ A := by
    have hu2p : 0 < u2 := by linarith
    have hterm : ∀ j, b j / (Real.exp (b j * u2) - 1) ≤ 1 / u2 := by
      intro j
      have hx : 0 < b j * u2 := mul_pos (hb j) hu2p
      have h1 : b j * u2 + 1 ≤ Real.exp (b j * u2) := Real.add_one_le_exp _
      rw [div_le_div_iff₀ (by linarith) hu2p]
      nlinarith [hb j]
    have hsum : odds b u2 ≤ k * (1 / u2) := by
      unfold odds
      calc (∑ j, b j / (Real.exp (b j * u2) - 1)) ≤ ∑ _j : Fin k, 1 / u2 :=
            Finset.sum_le_sum (fun j _ => hterm j)
        _ = k * (1 / u2) := by simp
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
    have : (k : ℝ) * (1 / u2) ≤ A / 2 := by
      rw [mul_one_div, div_le_iff₀ hu2p]
      have : 2 * (k : ℝ) / A * A = 2 * k := by field_simp
      nlinarith
    linarith
  obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc' hu12.le hcont ⟨hhigh, hlow⟩
  exact ⟨u, lt_of_lt_of_le hu1p hu.1, hu'⟩

open Real OMA.S_mo_48026 in
theorem OMA.m48_max {m k : ℕ} (a : Fin m → ℝ) (b : Fin k → ℝ) (hb : ∀ j, 0 < b j) (hk : 0 < k)
    (u : ℝ) (hu : 0 < u) (hodds : odds b u = ∑ i, a i) : Maximizes (likelihood a b) u⁻¹ := by
  set A := ∑ i, a i
  set G : ℝ → ℝ := fun u => -A * u + ∑ j, Real.log (1 - Real.exp (-(b j) * u)) with hG
  have hd : ∀ x, 0 < x → HasDerivAt G (-A + odds b x) x := fun x hx => OMA.m48_deriv b hb A x hx
  have hmono : MonotoneOn G (Set.Ioc 0 u) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc 0 u)
    · intro x hx; exact (hd x hx.1).continuousAt.continuousWithinAt
    · intro x hx; rw [interior_Ioc] at hx; exact (hd x hx.1).hasDerivWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      have := OMA.m48_odds_anti b hb hk hx.1 hx.2
      linarith
  have hanti : AntitoneOn G (Set.Ici u) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici u)
    · intro x hx; exact (hd x (lt_of_lt_of_le hu hx)).continuousAt.continuousWithinAt
    · intro x hx; rw [interior_Ici] at hx; exact (hd x (lt_trans hu hx)).hasDerivWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have := OMA.m48_odds_anti b hb hk hu hx
      linarith
  refine ⟨inv_pos.mpr hu, fun t ht => ?_⟩
  rw [OMA.m48_lik a b hb t ht, OMA.m48_lik a b hb u⁻¹ (inv_pos.mpr hu), inv_inv]
  apply Real.exp_le_exp.mpr
  change G t⁻¹ ≤ G u
  have htp : 0 < t⁻¹ := inv_pos.mpr ht
  rcases le_total t⁻¹ u with h | h
  · exact hmono ⟨htp, h⟩ ⟨hu, le_refl u⟩ h
  · exact hanti (Set.mem_Ici.mpr (le_refl u)) (Set.mem_Ici.mpr h) h

open Real OMA.S_mo_48026 in
theorem OMA.solution : type_of% @OMA.S_mo_48026.main := by
  intro m k a b ha hb hmk
  have part2 : 0 < m → 0 < k → ∃! u : ℝ,
      0 < u ∧ odds b u = ∑ i, a i ∧ Maximizes (likelihood a b) u⁻¹ := by
    intro hm hk
    have hA : 0 < ∑ i, a i := by
      have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      exact Finset.sum_pos (fun i _ => ha i) Finset.univ_nonempty
    obtain ⟨u, hu, hodds⟩ := OMA.m48_root b hb hk _ hA
    refine ⟨u, ⟨hu, hodds, OMA.m48_max a b hb hk u hu hodds⟩, ?_⟩
    rintro v ⟨hv, hvodds, -⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := OMA.m48_odds_anti b hb hk hv h; linarith
    · have := OMA.m48_odds_anti b hb hk hu h; linarith
  refine ⟨⟨fun ⟨s, hs0, hs⟩ => ?_, fun ⟨hm, hk⟩ => ?_⟩, part2⟩
  · by_contra hcon
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      have hk : 0 < k := by omega
      have := hs (s / 2) (by positivity)
      unfold likelihood at this
      simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul] at this
      have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
      have hlt : (∏ j, (1 - exp (-b j / s))) < ∏ j, (1 - exp (-b j / (s / 2))) := by
        apply Finset.prod_lt_prod_of_nonempty
        · intro j _
          have : exp (-b j / s) < 1 :=
            OMA.m48_explt _ (div_neg_of_neg_of_pos (by linarith [hb j]) hs0)
          linarith
        · intro j _
          have : exp (-b j / (s / 2)) < exp (-b j / s) := by
            apply Real.exp_lt_exp.mpr
            rw [div_lt_div_iff₀ (by positivity) hs0]
            nlinarith [hb j]
          linarith
        · exact Finset.univ_nonempty
      linarith
    · have hk : k = 0 := by
        by_contra hk0
        exact hcon ⟨hm, Nat.pos_of_ne_zero hk0⟩
      subst hk
      have := hs (2 * s) (by positivity)
      unfold likelihood at this
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at this
      have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      have hlt : (∏ i, exp (-a i / s)) < ∏ i, exp (-a i / (2 * s)) := by
        apply Finset.prod_lt_prod_of_nonempty
        · intro i _; exact Real.exp_pos _
        · intro i _
          apply Real.exp_lt_exp.mpr
          rw [div_lt_div_iff₀ hs0 (by positivity)]
          nlinarith [ha i]
        · exact Finset.univ_nonempty
      linarith
  · obtain ⟨u, ⟨hu, -, hmax⟩, -⟩ := part2 hm hk
    exact ⟨u⁻¹, hmax⟩
