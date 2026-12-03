import OMAStatements.S_mo_326427
import Mathlib

theorem mo326427_fin (n m H : ℕ) :
    {p : MvPolynomial (Fin n) ℤ | p.totalDegree ≤ m ∧ ∀ d, (p.coeff d).natAbs ≤ H}.Finite := by
  let Φ : MvPolynomial (Fin n) ℤ → (Fin n → Fin (m + 1)) → ℤ := fun p e =>
    p.coeff (Finsupp.equivFunOnFinite.symm (fun i => (e i : ℕ)))
  have hinj : Set.InjOn Φ
      {p : MvPolynomial (Fin n) ℤ | p.totalDegree ≤ m ∧ ∀ d, (p.coeff d).natAbs ≤ H} := by
    intro p hp q hq h
    ext d
    by_cases hd : ∀ i, d i ≤ m
    · have := congrFun h (fun i => ⟨d i, Nat.lt_succ_of_le (hd i)⟩)
      have hdd : (Finsupp.equivFunOnFinite.symm fun i => d i) = d := by
        ext i; simp
      simpa [Φ, hdd] using this
    · push Not at hd
      obtain ⟨i, hi⟩ := hd
      have hsum : d i ≤ ∑ j ∈ d.support, d j := by
        apply Finset.single_le_sum (fun j _ => Nat.zero_le _)
        rw [Finsupp.mem_support_iff]; omega
      rw [MvPolynomial.coeff_eq_zero_of_totalDegree_lt (by have := hp.1; omega),
        MvPolynomial.coeff_eq_zero_of_totalDegree_lt (by have := hq.1; omega)]
  apply Set.Finite.of_finite_image _ hinj
  apply (Set.Finite.pi (t := fun _ : (Fin n → Fin (m + 1)) => Set.Icc (-(H : ℤ)) H)
    (fun _ => Set.finite_Icc _ _)).subset
  rintro f ⟨p, hp, rfl⟩ e _
  have h1 := hp.2 (Finsupp.equivFunOnFinite.symm (fun i => (e i : ℕ)))
  have h2 : |p.coeff (Finsupp.equivFunOnFinite.symm (fun i => (e i : ℕ)))| ≤ (H : ℤ) := by
    rw [Int.abs_eq_natAbs]; exact_mod_cast h1
  exact abs_le.mp h2

open OMA.S_mo_326427 in
theorem OMA.solution : type_of% @OMA.S_mo_326427.main := by
  intro n m H hH
  have one_mem : ∀ a : Fin n → ℂ, (1 : ℝ) ∈ Values m H a := by
    intro a
    refine ⟨1, ⟨one_ne_zero, by simp, fun d => ?_⟩, by simp⟩
    rw [MvPolynomial.coeff_one]
    split_ifs <;> simp <;> omega
  have hS := mo326427_fin n m H
  set S := {p : MvPolynomial (Fin n) ℤ | p.totalDegree ≤ m ∧ ∀ d, (p.coeff d).natAbs ≤ H}
  let P : MvPolynomial (Fin n) ℤ := ∏ p ∈ (hS.toFinset.filter (fun p => p ≠ 0)), p
  have hP : P ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    exact (Finset.mem_filter.mp hp).2
  obtain ⟨x, hx⟩ : ∃ x : Fin n → ℤ, MvPolynomial.eval x P ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hP
    apply MvPolynomial.funext
    intro x
    simp [hc x]
  have hnz : ∀ p : MvPolynomial (Fin n) ℤ, Admissible m H p → MvPolynomial.eval x p ≠ 0 := by
    intro p hp
    have hmem : p ∈ hS.toFinset.filter (fun p => p ≠ 0) := by
      rw [Finset.mem_filter, Set.Finite.mem_toFinset]
      exact ⟨⟨hp.2.1, hp.2.2⟩, hp.1⟩
    rw [map_prod, Finset.prod_ne_zero_iff] at hx
    exact hx p hmem
  refine ⟨⟨fun i => (x i : ℂ), one_mem _, ?_⟩, ?_⟩
  · rintro v ⟨p, hp, rfl⟩
    have e : MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun i => (x i : ℂ)) p =
        ((MvPolynomial.eval x p : ℤ) : ℂ) := by
      rw [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom]
      have := MvPolynomial.eval₂_comp_left (Int.castRingHom ℂ) (RingHom.id ℤ) x p
      simpa [Function.comp_def] using this.symm
    rw [e, Complex.norm_intCast]
    have h1 : (1 : ℤ) ≤ |MvPolynomial.eval x p| := Int.one_le_abs (hnz p hp)
    have h2 : ((1 : ℤ) : ℝ) ≤ ((|MvPolynomial.eval x p| : ℤ) : ℝ) := by exact_mod_cast h1
    simpa [Int.cast_abs] using h2
  · rintro v ⟨a, ha⟩
    exact ha.2 (one_mem a)
