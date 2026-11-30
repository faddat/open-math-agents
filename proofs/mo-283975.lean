import OMAStatements.S_mo_283975

-- Credit: @faddat

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_283975.main) := by
  intro h
  have i1 : @Algebra.FiniteType ℤ (Localization.Away (2:ℤ)) _ _ (Ring.toIntAlgebra _) := by
    have := IsLocalization.Away.finitePresentation (2:ℤ) (S := Localization.Away (2:ℤ))
    have h2 := Algebra.FiniteType.of_finitePresentation (R := ℤ) (A := Localization.Away (2:ℤ))
    convert h2
    all_goals first | rfl | exact Subsingleton.elim _ _
  have i2 : Module.Flat ℤ (Localization.Away (2:ℤ)) := by
    have h2 := IsLocalization.flat (Localization.Away (2:ℤ)) (Submonoid.powers (2:ℤ))
    convert h2
    all_goals first | rfl | exact Subsingleton.elim _ _
  let φ : Localization.Away (2:ℤ) →+* ℚ :=
    IsLocalization.Away.lift (2:ℤ) (g := Int.castRingHom ℚ) (by norm_num)
  have i3 : Nontrivial (Localization.Away (2:ℤ)) := φ.domain_nontrivial
  obtain ⟨d, g, hinj, hfin⟩ := @h (Localization.Away (2:ℤ)) _ i3 i1 i2
  have hC : ∀ n : ℤ, g (MvPolynomial.C n) = (n : Localization.Away (2:ℤ)) := fun n =>
    eq_intCast ((g : MvPolynomial (Fin d) ℤ →+* Localization.Away (2:ℤ)).comp MvPolynomial.C) n
  -- d = 0
  have hd : d = 0 := by
    by_contra hd
    obtain ⟨i⟩ : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers (2:ℤ)) (g (MvPolynomial.X i))
    simp only [eq_intCast] at hs
    have hP : g (MvPolynomial.C (s:ℤ) * MvPolynomial.X i - MvPolynomial.C a) = 0 := by
      simp only [map_sub, map_mul, hC]
      linear_combination hs
    have hP0 := hinj (hP.trans (map_zero g).symm)
    have e0 := congrArg (MvPolynomial.eval (fun _ => (0:ℤ))) hP0
    have e1 := congrArg (MvPolynomial.eval (fun _ => (1:ℤ))) hP0
    simp at e0 e1
    obtain ⟨n, hn⟩ := s.2
    have : (s:ℤ) ≠ 0 := by rw [← hn]; positivity
    omega
  subst hd
  have hint : (Int.castRingHom (Localization.Away (2:ℤ))).IsIntegral := by
    have hC : (MvPolynomial.C : ℤ →+* MvPolynomial (Fin 0) ℤ).IsIntegral :=
      RingHom.isIntegral_of_surjective _ (MvPolynomial.C_surjective (Fin 0))
    have := RingHom.IsIntegral.trans _ _ hC hfin.to_isIntegral
    have e : Int.castRingHom (Localization.Away (2:ℤ)) =
        (g : MvPolynomial (Fin 0) ℤ →+* Localization.Away (2:ℤ)).comp MvPolynomial.C :=
      RingHom.ext_int _ _
    rw [e]; exact this
  obtain ⟨p, hp, hp0⟩ := hint (IsLocalization.Away.invSelf (2:ℤ))
  have hx' : IsIntegral ℤ (φ (IsLocalization.Away.invSelf (2:ℤ))) := by
    refine ⟨p, hp, ?_⟩
    have := congrArg φ hp0
    rw [Polynomial.hom_eval₂, map_zero] at this
    have e : φ.comp (Int.castRingHom (Localization.Away (2:ℤ))) = algebraMap ℤ ℚ :=
      RingHom.ext_int _ _
    rw [e] at this; exact this
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).1 hx'
  have h2 : φ (IsLocalization.Away.invSelf (2:ℤ)) * 2 = 1 := by
    have := IsLocalization.Away.mul_invSelf (S := Localization.Away (2:ℤ)) (2:ℤ)
    have h3 := congrArg φ this
    simp only [map_mul, eq_intCast, map_intCast, map_one] at h3
    rw [mul_comm]; exact_mod_cast h3
  rw [← hy] at h2
  simp only [eq_intCast] at h2
  have : (y:ℤ) * 2 = 1 := by exact_mod_cast h2
  omega
