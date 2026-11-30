import OMAStatements.S_mo_251464

-- Credit: @faddat

open MvPolynomial

/-- Modulo an ideal containing all `X i - g i`, every polynomial is congruent to its
image under the substitution `X i ↦ g i`. -/
theorem OMA.aux_sub_mem (p : Ideal (MvPolynomial (Fin 3) ℚ))
    (g : Fin 3 → MvPolynomial (Fin 3) ℚ) (hg : ∀ i, X i - g i ∈ p)
    (f : MvPolynomial (Fin 3) ℚ) : f - aeval g f ∈ p := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_eq]
  | add f1 f2 h1 h2 =>
    have := p.add_mem h1 h2
    convert this using 1
    simp only [map_add]
    ring
  | mul_X f i h =>
    have := p.add_mem (p.mul_mem_right (X i) h) (p.mul_mem_left (aeval g f) (hg i))
    convert this using 1
    simp only [map_mul, aeval_X]
    ring

/-- A prime of `ℚ[X₀,X₁,X₂]` containing the three variables has height at least `3`. -/
theorem OMA.aux_height (p : Ideal (MvPolynomial (Fin 3) ℚ)) [p.IsPrime]
    (h0 : (X 0 : MvPolynomial (Fin 3) ℚ) ∈ p) (h1 : (X 1 : MvPolynomial (Fin 3) ℚ) ∈ p)
    (h2 : (X 2 : MvPolynomial (Fin 3) ℚ) ∈ p) : 3 ≤ p.height := by
  let g1 : Fin 3 → MvPolynomial (Fin 3) ℚ := ![0, X 1, X 2]
  let g2 : Fin 3 → MvPolynomial (Fin 3) ℚ := ![0, 0, X 2]
  let φ1 : MvPolynomial (Fin 3) ℚ →+* MvPolynomial (Fin 3) ℚ := (aeval g1).toRingHom
  let φ2 : MvPolynomial (Fin 3) ℚ →+* MvPolynomial (Fin 3) ℚ := (aeval g2).toRingHom
  have hφ1 : ∀ f, φ1 f = aeval g1 f := fun f => rfl
  have hφ2 : ∀ f, φ2 f = aeval g2 f := fun f => rfl
  have : (RingHom.ker φ1).IsPrime := RingHom.ker_isPrime φ1
  have : (RingHom.ker φ2).IsPrime := RingHom.ker_isPrime φ2
  have hq1 : (⊥ : Ideal (MvPolynomial (Fin 3) ℚ)) < RingHom.ker φ1 := by
    refine lt_of_le_of_ne bot_le ?_
    intro e
    have hm : (X 0 : MvPolynomial (Fin 3) ℚ) ∈ RingHom.ker φ1 := by
      simp [RingHom.mem_ker, hφ1, g1]
    rw [← e] at hm
    simp at hm
  have hq12 : RingHom.ker φ1 < RingHom.ker φ2 := by
    refine lt_of_le_of_ne ?_ ?_
    · intro f hf
      have hg : ∀ i, X i - g1 i ∈ RingHom.ker φ2 := by
        intro i
        fin_cases i <;> simp [RingHom.mem_ker, hφ2, g1, g2]
      have := OMA.aux_sub_mem (RingHom.ker φ2) g1 hg f
      rw [RingHom.mem_ker, hφ1] at hf
      rw [hf, sub_zero] at this
      exact this
    · intro e
      have hm : (X 1 : MvPolynomial (Fin 3) ℚ) ∈ RingHom.ker φ2 := by
        simp [RingHom.mem_ker, hφ2, g2]
      rw [← e] at hm
      simp [RingHom.mem_ker, hφ1, g1] at hm
  have hq2p : RingHom.ker φ2 < p := by
    refine lt_of_le_of_ne ?_ ?_
    · intro f hf
      have hg : ∀ i, X i - g2 i ∈ p := by
        intro i
        fin_cases i <;> simp [g2, h0, h1]
      have := OMA.aux_sub_mem p g2 hg f
      rw [RingHom.mem_ker, hφ2] at hf
      rw [hf, sub_zero] at this
      exact this
    · intro e
      have hm : (X 2 : MvPolynomial (Fin 3) ℚ) ∈ RingHom.ker φ2 := by
        rw [e]; exact h2
      simp [RingHom.mem_ker, hφ2, g2] at hm
  have e1 := Ideal.height_add_one_le_of_lt_of_isPrime hq1
  have e2 := Ideal.height_add_one_le_of_lt_of_isPrime hq12
  have e3 := Ideal.height_add_one_le_of_lt_of_isPrime hq2p
  have a1 : (1 : ℕ∞) ≤ (RingHom.ker φ1).height := le_trans le_add_self e1
  have a2 : (2 : ℕ∞) ≤ (RingHom.ker φ2).height := by
    refine le_trans ?_ e2
    calc (2 : ℕ∞) = 1 + 1 := by norm_num
      _ ≤ _ := by gcongr
  refine le_trans ?_ e3
  calc (3 : ℕ∞) = 2 + 1 := by norm_num
    _ ≤ _ := by gcongr

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_251464.main) := by
  intro h
  let a : MvPolynomial (Fin 3) ℚ := 1 + X 2
  let b : MvPolynomial (Fin 3) ℚ := 1 + X 1 * a
  let c : MvPolynomial (Fin 3) ℚ := 1 + X 0 * a * b
  let f : Fin 3 → MvPolynomial (Fin 3) ℚ := ![a * b * X 0, a * c * X 1, b * c * X 2]
  have hf0 : f 0 = a * b * X 0 := rfl
  have hf1 : f 1 = a * c * X 1 := rfl
  have hf2 : f 2 = b * c * X 2 := rfl
  -- the three common-factor polynomials are not units
  have ha : ¬ IsUnit a := by
    intro hu
    have := hu.map (eval (![0, 0, -1] : Fin 3 → ℚ))
    simp [a] at this
  have hb : ¬ IsUnit b := by
    intro hu
    have := hu.map (eval (![0, 1, -2] : Fin 3 → ℚ))
    simp [a, b] at this
    norm_num at this
  have hc : ¬ IsUnit c := by
    intro hu
    have := hu.map (eval (![-1, 0, 0] : Fin 3 → ℚ))
    simp [a, b, c] at this
  -- key: a prime containing all f i contains the variables
  have key : ∀ p : Ideal (MvPolynomial (Fin 3) ℚ), p.IsPrime → (∀ i, f i ∈ p) →
      (X 0 : MvPolynomial (Fin 3) ℚ) ∈ p ∧ (X 1 : MvPolynomial (Fin 3) ℚ) ∈ p ∧
      (X 2 : MvPolynomial (Fin 3) ℚ) ∈ p := by
    intro p hp hfp
    have h1p : (1 : MvPolynomial (Fin 3) ℚ) ∉ p := fun h1 => hp.ne_top ((Ideal.eq_top_iff_one p).2 h1)
    have m0 := hfp 0
    have m1 := hfp 1
    have m2 := hfp 2
    rw [hf0] at m0
    rw [hf1] at m1
    rw [hf2] at m2
    have nac : a ∈ p → c ∈ p → False := by
      intro h1 h2
      apply h1p
      have := p.sub_mem h2 (p.mul_mem_left (X 0 * b) h1)
      convert this using 1
      simp only [c]; ring
    have nbc : b ∈ p → c ∈ p → False := by
      intro h1 h2
      apply h1p
      have := p.sub_mem h2 (p.mul_mem_left (X 0 * a) h1)
      convert this using 1
      simp only [c]; ring
    have nab : a ∈ p → b ∈ p → False := by
      intro h1 h2
      apply h1p
      have := p.sub_mem h2 (p.mul_mem_left (X 1) h1)
      convert this using 1
      simp only [b]; ring
    have naW : a ∈ p → (X 2 : MvPolynomial (Fin 3) ℚ) ∈ p → False := by
      intro h1 h2
      apply h1p
      have := p.sub_mem h1 h2
      convert this using 1
      simp only [a]; ring
    have nbZ : b ∈ p → (X 1 : MvPolynomial (Fin 3) ℚ) ∈ p → False := by
      intro h1 h2
      apply h1p
      have := p.sub_mem h1 (p.mul_mem_right a h2)
      convert this using 1
      simp only [b]; ring
    have ncY : c ∈ p → (X 0 : MvPolynomial (Fin 3) ℚ) ∈ p → False := by
      intro h1 h2
      apply h1p
      have := p.sub_mem h1 (p.mul_mem_right (a * b) h2)
      convert this using 1
      simp only [c]; ring
    have na : a ∉ p := by
      intro h1
      rcases hp.mem_or_mem m2 with h2 | h2
      · rcases hp.mem_or_mem h2 with h3 | h3
        · exact nab h1 h3
        · exact nac h1 h3
      · exact naW h1 h2
    have nb : b ∉ p := by
      intro h1
      rcases hp.mem_or_mem m1 with h2 | h2
      · rcases hp.mem_or_mem h2 with h3 | h3
        · exact na h3
        · exact nbc h1 h3
      · exact nbZ h1 h2
    have nc : c ∉ p := by
      intro h1
      rcases hp.mem_or_mem m0 with h2 | h2
      · rcases hp.mem_or_mem h2 with h3 | h3
        · exact na h3
        · exact nb h3
      · exact ncY h1 h2
    refine ⟨?_, ?_, ?_⟩
    · rcases hp.mem_or_mem m0 with h2 | h2
      · rcases hp.mem_or_mem h2 with h3 | h3
        · exact absurd h3 na
        · exact absurd h3 nb
      · exact h2
    · rcases hp.mem_or_mem m1 with h2 | h2
      · rcases hp.mem_or_mem h2 with h3 | h3
        · exact absurd h3 na
        · exact absurd h3 nc
      · exact h2
    · rcases hp.mem_or_mem m2 with h2 | h2
      · rcases hp.mem_or_mem h2 with h3 | h3
        · exact absurd h3 nb
        · exact absurd h3 nc
      · exact h2
  -- the ideal generated by the f i is proper
  have hle : Ideal.span (Set.range f) ≤
      RingHom.ker (eval (0 : Fin 3 → ℚ) : MvPolynomial (Fin 3) ℚ →+* ℚ) := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> simp [f, RingHom.mem_ker]
  have hne : Ideal.span (Set.range f) ≠ ⊤ := by
    intro e
    rw [e] at hle
    have : (1 : MvPolynomial (Fin 3) ℚ) ∈
        RingHom.ker (eval (0 : Fin 3 → ℚ) : MvPolynomial (Fin 3) ℚ →+* ℚ) := hle trivial
    simp [RingHom.mem_ker] at this
  -- height of the full ideal is 3
  have hI : (Ideal.span (Set.range f)).height = ((3 : ℕ) : ℕ∞) := by
    apply le_antisymm
    · obtain ⟨p, hp⟩ := Ideal.nonempty_minimalPrimes hne
      rw [Ideal.height_eq_inf_minimalPrimes]
      refine (iInf₂_le p hp).trans ?_
      have hs : ((Finset.univ.image f : Finset (MvPolynomial (Fin 3) ℚ)) : Set _) = Set.range f := by
        simp
      rw [← hs] at hp
      refine (Ideal.height_le_card_of_mem_minimalPrimes_span_finset hp).trans ?_
      have : (Finset.univ.image f).card ≤ 3 := by
        simpa using (Finset.card_image_le (s := (Finset.univ : Finset (Fin 3))) (f := f))
      exact_mod_cast this
    · rw [Ideal.height_eq_inf_minimalPrimes]
      refine le_iInf₂ (fun p hp => ?_)
      have := hp.isPrime
      have hsub : Ideal.span (Set.range f) ≤ p := hp.le
      obtain ⟨k0, k1, k2⟩ := key p hp.isPrime (fun i => hsub (Ideal.subset_span ⟨i, rfl⟩))
      exact_mod_cast OMA.aux_height p k0 k1 k2
  obtain ⟨l, hl⟩ := h ℚ 3 3 f (by norm_num) hI
  -- but each pair lies in a principal ideal generated by a non-unit
  have hpair : (Ideal.span (f '' {i | i ≠ l})).height ≤ 1 := by
    have : ∃ g : MvPolynomial (Fin 3) ℚ, ¬ IsUnit g ∧ ∀ i, i ≠ l → g ∣ f i := by
      fin_cases l
      · refine ⟨c, hc, ?_⟩
        intro i hi
        fin_cases i
        · exact absurd rfl hi
        · exact ⟨a * X 1, hf1.trans (by ring)⟩
        · exact ⟨b * X 2, hf2.trans (by ring)⟩
      · refine ⟨b, hb, ?_⟩
        intro i hi
        fin_cases i
        · exact ⟨a * X 0, hf0.trans (by ring)⟩
        · exact absurd rfl hi
        · exact ⟨c * X 2, hf2.trans (by ring)⟩
      · refine ⟨a, ha, ?_⟩
        intro i hi
        fin_cases i
        · exact ⟨b * X 0, hf0.trans (by ring)⟩
        · exact ⟨c * X 1, hf1.trans (by ring)⟩
        · exact absurd rfl hi
    obtain ⟨g, hg, hdiv⟩ := this
    refine le_trans (Ideal.height_mono ?_) (Ideal.height_span_singleton_le_one hg)
    rw [Ideal.span_le]
    rintro _ ⟨i, hi, rfl⟩
    exact Ideal.mem_span_singleton.2 (hdiv i hi)
  rw [hl] at hpair
  have : (2 : ℕ) ≤ 1 := by exact_mod_cast hpair
  omega
