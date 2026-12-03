import OMAStatements.S_mo_409204
import Mathlib

/-- The discriminant value only depends on `N` modulo `2a`, up to integers. -/
theorem OMA.mo_409204_disc (a : ℕ) [NeZero (a * 2)] (ha : a ≠ 0) (N : ℤ) (w : ℚ) (m : ℤ)
    (hm : (N : ℚ) ^ 2 / (4 * (a : ℚ)) - w = m) :
    OMA.S_mo_409204.discriminantValue a (N : ZMod (a * 2)) = (w : AddCircle (1 : ℚ)) := by
  unfold OMA.S_mo_409204.discriminantValue
  set t : ℤ := N / ((a * 2 : ℕ) : ℤ) with ht
  have hv : (((N : ZMod (a * 2)).val : ℕ) : ℤ) = N - ((a * 2 : ℕ) : ℤ) * t := by
    rw [ZMod.val_intCast, Int.emod_def, ← ht]
  have hvq : (((N : ZMod (a * 2)).val : ℕ) : ℚ) = (N : ℚ) - 2 * (a : ℚ) * (t : ℚ) := by
    have := congrArg (fun z : ℤ => (z : ℚ)) hv
    push_cast at this
    rw [this]
    ring
  rw [hvq]
  have haq : (a : ℚ) ≠ 0 := by exact_mod_cast ha
  apply (QuotientAddGroup.eq_iff_sub_mem).mpr
  rw [AddSubgroup.mem_zmultiples_iff]
  refine ⟨m - N * t + a * t ^ 2, ?_⟩
  rw [zsmul_eq_mul, mul_one]
  push_cast
  rw [← hm]
  field_simp
  ring

theorem OMA.mo_409204_two (a : ℕ) (ha : Odd a) : OMA.S_mo_409204.TwoSummands a := by
  have ha0 : a ≠ 0 := by have := ha.pos; omega
  haveI : NeZero a := ⟨ha0⟩
  haveI : NeZero (a * 2) := ⟨by omega⟩
  let f1 : ℤ →+ ZMod (a * 2) := (AddMonoidHom.mulLeft (2 : ZMod (a * 2))).comp (Int.castAddHom _)
  have hf1 : f1 (a : ℤ) = 0 := by
    show (2 : ZMod (a * 2)) * (((a : ℤ)) : ZMod (a * 2)) = 0
    have : ((a * 2 : ℕ) : ZMod (a * 2)) = 0 := ZMod.natCast_self _
    push_cast at this ⊢
    linear_combination this
  let f2 : ℤ →+ ZMod (a * 2) := (AddMonoidHom.mulLeft ((a : ZMod (a * 2)))).comp (Int.castAddHom _)
  have hf2 : f2 ((2 : ℕ) : ℤ) = 0 := by
    show ((a : ZMod (a * 2))) * ((((2 : ℕ) : ℤ)) : ZMod (a * 2)) = 0
    have : ((a * 2 : ℕ) : ZMod (a * 2)) = 0 := ZMod.natCast_self _
    push_cast at this ⊢
    linear_combination this
  let g1 := ZMod.lift a ⟨f1, hf1⟩
  let g2 := ZMod.lift 2 ⟨f2, hf2⟩
  let h : ZMod a × ZMod 2 →+ ZMod (a * 2) :=
    g1.comp (AddMonoidHom.fst _ _) + g2.comp (AddMonoidHom.snd _ _)
  have hform : ∀ x y : ℤ, h ((x : ZMod a), (y : ZMod 2)) = ((2 * x + a * y : ℤ) : ZMod (a * 2)) := by
    intro x y
    show g1 (x : ZMod a) + g2 (y : ZMod 2) = _
    rw [ZMod.lift_coe, ZMod.lift_coe]
    show (2 : ZMod (a * 2)) * ((x : ℤ) : ZMod (a * 2)) + (a : ZMod (a * 2)) * ((y : ℤ) : ZMod (a * 2)) = _
    push_cast
    ring
  have hinj : Function.Injective h := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨x, y⟩ hxy
    obtain ⟨X, rfl⟩ := ZMod.intCast_surjective x
    obtain ⟨Y, rfl⟩ := ZMod.intCast_surjective y
    rw [hform, ZMod.intCast_zmod_eq_zero_iff_dvd] at hxy
    obtain ⟨c, hc⟩ := hxy
    obtain ⟨m, hm⟩ := ha
    have haY : (a : ℤ) * Y = 2 * ((m : ℤ) * Y) + Y := by rw [hm]; push_cast; ring
    push_cast at hc
    have hY : ∃ Y', Y = 2 * Y' := by
      generalize (m : ℤ) * Y = W at haY
      have : 2 * X + (a : ℤ) * Y = (a : ℤ) * 2 * c := hc
      rw [haY] at this
      have h2 : (a : ℤ) * 2 * c = 2 * ((a : ℤ) * c) := by ring
      rw [h2] at this
      generalize (a : ℤ) * c = A at this
      exact ⟨A - X - W, by omega⟩
    obtain ⟨Y', rfl⟩ := hY
    have hX : (a : ℤ) ∣ X := ⟨c - Y', by linarith⟩
    ext
    · show ((X : ℤ) : ZMod a) = 0
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd X a).mpr hX
    · show ((2 * Y' : ℤ) : ZMod 2) = 0
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr ⟨Y', by push_cast; ring⟩
  have hcard : Fintype.card (ZMod a × ZMod 2) = Fintype.card (ZMod (a * 2)) := by
    simp [ZMod.card]
  let e := AddEquiv.ofBijective h ((Fintype.bijective_iff_injective_and_card h).mpr ⟨hinj, hcard⟩)
  refine ⟨e, fun x y => ⟨hform x y, ?_⟩⟩
  show OMA.S_mo_409204.discriminantValue a (h ((x : ZMod a), (y : ZMod 2))) = _
  rw [hform]
  apply OMA.mo_409204_disc a ha0 _ _ (x * y)
  have haq : (a : ℚ) ≠ 0 := by exact_mod_cast ha0
  push_cast
  field_simp
  ring

theorem OMA.mo_409204_three (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpo : Odd p) (hqo : Odd q)
    (hpq : p ≠ q) : OMA.S_mo_409204.ThreeSummands p q := by
  have hp0 : p ≠ 0 := hp.ne_zero
  have hq0 : q ≠ 0 := hq.ne_zero
  haveI : NeZero p := ⟨hp0⟩
  haveI : NeZero q := ⟨hq0⟩
  have hN0 : p * q * 2 ≠ 0 := by positivity
  haveI : NeZero (p * q * 2) := ⟨hN0⟩
  have hNz : ((p * q * 2 : ℕ) : ZMod (p * q * 2)) = 0 := ZMod.natCast_self _
  let f1 : ℤ →+ ZMod (p * q * 2) :=
    (AddMonoidHom.mulLeft ((2 * q : ℕ) : ZMod (p * q * 2))).comp (Int.castAddHom _)
  have hf1 : f1 (p : ℤ) = 0 := by
    show (((2 * q : ℕ)) : ZMod (p * q * 2)) * (((p : ℤ)) : ZMod (p * q * 2)) = 0
    push_cast at hNz ⊢
    linear_combination hNz
  let f2 : ℤ →+ ZMod (p * q * 2) :=
    (AddMonoidHom.mulLeft ((2 * p : ℕ) : ZMod (p * q * 2))).comp (Int.castAddHom _)
  have hf2 : f2 (q : ℤ) = 0 := by
    show (((2 * p : ℕ)) : ZMod (p * q * 2)) * (((q : ℤ)) : ZMod (p * q * 2)) = 0
    push_cast at hNz ⊢
    linear_combination hNz
  let f3 : ℤ →+ ZMod (p * q * 2) :=
    (AddMonoidHom.mulLeft ((p * q : ℕ) : ZMod (p * q * 2))).comp (Int.castAddHom _)
  have hf3 : f3 ((2 : ℕ) : ℤ) = 0 := by
    show (((p * q : ℕ)) : ZMod (p * q * 2)) * ((((2 : ℕ) : ℤ)) : ZMod (p * q * 2)) = 0
    push_cast at hNz ⊢
    linear_combination hNz
  let g1 := ZMod.lift p ⟨f1, hf1⟩
  let g2 := ZMod.lift q ⟨f2, hf2⟩
  let g3 := ZMod.lift 2 ⟨f3, hf3⟩
  let h : (ZMod p × ZMod q) × ZMod 2 →+ ZMod (p * q * 2) :=
    (g1.comp (AddMonoidHom.fst _ _)).comp (AddMonoidHom.fst _ _) +
      (g2.comp (AddMonoidHom.snd _ _)).comp (AddMonoidHom.fst _ _) +
      g3.comp (AddMonoidHom.snd _ _)
  have hform : ∀ x y z : ℤ, h (((x : ZMod p), (y : ZMod q)), (z : ZMod 2)) =
      ((2 * ((q : ℤ) * x + (p : ℤ) * y) + (p : ℤ) * (q : ℤ) * z : ℤ) : ZMod (p * q * 2)) := by
    intro x y z
    show g1 (x : ZMod p) + g2 (y : ZMod q) + g3 (z : ZMod 2) = _
    rw [ZMod.lift_coe, ZMod.lift_coe, ZMod.lift_coe]
    show ((2 * q : ℕ) : ZMod (p * q * 2)) * ((x : ℤ) : ZMod (p * q * 2)) +
      ((2 * p : ℕ) : ZMod (p * q * 2)) * ((y : ℤ) : ZMod (p * q * 2)) +
      ((p * q : ℕ) : ZMod (p * q * 2)) * ((z : ℤ) : ZMod (p * q * 2)) = _
    push_cast
    ring
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have hinj : Function.Injective h := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨⟨x, y⟩, z⟩ hxyz
    obtain ⟨X, rfl⟩ := ZMod.intCast_surjective x
    obtain ⟨Y, rfl⟩ := ZMod.intCast_surjective y
    obtain ⟨Z, rfl⟩ := ZMod.intCast_surjective z
    rw [hform, ZMod.intCast_zmod_eq_zero_iff_dvd] at hxyz
    obtain ⟨c, hc⟩ := hxyz
    push_cast at hc
    have hpqo : Odd (p * q) := hpo.mul hqo
    obtain ⟨m, hm⟩ := hpqo
    have hpqZ : (p : ℤ) * q * Z = 2 * ((m : ℤ) * Z) + Z := by
      have : ((p * q : ℕ) : ℤ) = 2 * m + 1 := by rw [hm]; push_cast; ring
      push_cast at this
      rw [this]; ring
    have hZ : ∃ Z', Z = 2 * Z' := by
      have h1 : 2 * ((q : ℤ) * X + (p : ℤ) * Y) + (p : ℤ) * q * Z = (p : ℤ) * q * 2 * c := hc
      rw [hpqZ] at h1
      have h2 : (p : ℤ) * q * 2 * c = 2 * ((p : ℤ) * q * c) := by ring
      rw [h2] at h1
      generalize (q : ℤ) * X + (p : ℤ) * Y = A at h1
      generalize (p : ℤ) * q * c = B at h1
      generalize (m : ℤ) * Z = W at h1
      exact ⟨B - A - W, by omega⟩
    obtain ⟨Z', rfl⟩ := hZ
    have hlin : (q : ℤ) * X + (p : ℤ) * Y = (p : ℤ) * q * (c - Z') := by linarith
    have hpX : (p : ℤ) ∣ X := by
      have h1 : (p : ℤ) ∣ (q : ℤ) * X := ⟨q * (c - Z') - Y, by linarith⟩
      exact (Int.isCoprime_iff_gcd_eq_one.mpr (by
        rw [Int.gcd_natCast_natCast]; exact hcop)).dvd_of_dvd_mul_left h1
    have hqY : (q : ℤ) ∣ Y := by
      have h1 : (q : ℤ) ∣ (p : ℤ) * Y := ⟨p * (c - Z') - X, by linarith⟩
      exact (Int.isCoprime_iff_gcd_eq_one.mpr (by
        rw [Int.gcd_natCast_natCast]; exact hcop.symm)).dvd_of_dvd_mul_left h1
    ext
    · show ((X : ℤ) : ZMod p) = 0
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd X p).mpr hpX
    · show ((Y : ℤ) : ZMod q) = 0
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd Y q).mpr hqY
    · show ((2 * Z' : ℤ) : ZMod 2) = 0
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr ⟨Z', by push_cast; ring⟩
  have hcard : Fintype.card ((ZMod p × ZMod q) × ZMod 2) = Fintype.card (ZMod (p * q * 2)) := by
    simp [ZMod.card]
  let e := AddEquiv.ofBijective h ((Fintype.bijective_iff_injective_and_card h).mpr ⟨hinj, hcard⟩)
  refine ⟨e, fun x y z => ⟨hform x y z, ?_⟩⟩
  show OMA.S_mo_409204.discriminantValue (p * q) (h (((x : ZMod p), (y : ZMod q)), (z : ZMod 2))) = _
  rw [hform]
  apply OMA.mo_409204_disc (p * q) (by positivity) _ _ (2 * x * y + q * x * z + p * y * z)
  have hpq' : (p : ℚ) ≠ 0 := by exact_mod_cast hp0
  have hqq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq0
  push_cast
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_409204.main := by
  refine ⟨OMA.mo_409204_two 3 (by decide), fun p hp hpo => OMA.mo_409204_two p hpo,
    fun p q hp hq hpo hqo => ?_⟩
  split_ifs with hpq
  · exact OMA.mo_409204_two (p * q) (hpo.mul hqo)
  · exact OMA.mo_409204_three p q hp hq hpo hqo hpq
