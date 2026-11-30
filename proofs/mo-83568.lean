import OMAStatements.S_mo_83568

-- Credit: @faddat

open Polynomial in
/-- The grading of `ℚ × ℚ[X]`: the first factor sits in degree `0`, and `X` has degree `1`. -/
def OMA.gr83568 (n : ℕ) : AddSubgroup (ℚ × ℚ[X]) where
  carrier := {x | (n ≠ 0 → x.1 = 0) ∧ ∃ c : ℚ, x.2 = monomial n c}
  zero_mem' := ⟨fun _ => rfl, 0, by simp⟩
  add_mem' := by
    rintro x y ⟨hx1, c, hc⟩ ⟨hy1, d, hd⟩
    refine ⟨fun hn => ?_, c + d, ?_⟩
    · simp [hx1 hn, hy1 hn]
    · simp [hc, hd]
  neg_mem' := by
    rintro x ⟨hx1, c, hc⟩
    refine ⟨fun hn => ?_, -c, ?_⟩
    · simp [hx1 hn]
    · simp [hc]

open Polynomial in
theorem OMA.mem_gr83568 (n : ℕ) (x : ℚ × ℚ[X]) :
    x ∈ OMA.gr83568 n ↔ (n ≠ 0 → x.1 = 0) ∧ ∃ c : ℚ, x.2 = monomial n c := Iff.rfl

open Polynomial in
theorem OMA.gradedMonoid83568 : SetLike.GradedMonoid OMA.gr83568 where
  one_mem := by
    rw [OMA.mem_gr83568]
    exact ⟨fun h => absurd rfl h, 1, by simp⟩
  mul_mem := by
    rintro i j x y ⟨hx1, c, hc⟩ ⟨hy1, d, hd⟩
    rw [OMA.mem_gr83568]
    refine ⟨fun hn => ?_, c * d, ?_⟩
    · have : i ≠ 0 ∨ j ≠ 0 := by omega
      rcases this with h | h
      · simp [hx1 h]
      · simp [hy1 h]
    · simp [hc, hd, monomial_mul_monomial]

open Polynomial in
/-- Embedding of the first factor into degree `0`. -/
noncomputable def OMA.embA83568 : ℚ →+ OMA.gr83568 0 where
  toFun a := ⟨(a, 0), fun h => absurd rfl h, 0, by simp⟩
  map_zero' := rfl
  map_add' a b := by
    apply Subtype.ext
    simp

open Polynomial in
/-- Embedding of the monomials of degree `n` into degree `n`. -/
noncomputable def OMA.embB83568 (n : ℕ) : ℚ →+ OMA.gr83568 n where
  toFun c := ⟨(0, monomial n c), fun _ => rfl, c, rfl⟩
  map_zero' := by
    apply Subtype.ext
    simp
  map_add' a b := by
    apply Subtype.ext
    simp

open Polynomial in
/-- The decomposition map. -/
noncomputable def OMA.dec83568 : (ℚ × ℚ[X]) →+ DirectSum ℕ (fun i => OMA.gr83568 i) :=
  ((DirectSum.of (fun i => OMA.gr83568 i) 0).comp OMA.embA83568).comp (AddMonoidHom.fst ℚ ℚ[X]) +
    (Polynomial.lsum (R := ℤ) (fun n =>
      ((DirectSum.of (fun i => OMA.gr83568 i) n).comp (OMA.embB83568 n)).toIntLinearMap)).toAddMonoidHom.comp
      (AddMonoidHom.snd ℚ ℚ[X])

open Polynomial in
theorem OMA.dec83568_apply (a : ℚ) (n : ℕ) (c : ℚ) :
    OMA.dec83568 (a, monomial n c) =
      DirectSum.of (fun i => OMA.gr83568 i) 0 (OMA.embA83568 a) +
        DirectSum.of (fun i => OMA.gr83568 i) n (OMA.embB83568 n c) := by
  simp [OMA.dec83568, Polynomial.lsum_apply, Polynomial.sum_monomial_index]

open Polynomial in
noncomputable abbrev OMA.decomp83568 : DirectSum.Decomposition OMA.gr83568 :=
  DirectSum.Decomposition.ofAddHom OMA.gr83568 OMA.dec83568
    (by
      have hA : ∀ a : ℚ, (DirectSum.coeAddMonoidHom OMA.gr83568) (OMA.dec83568 (a, 0)) = (a, 0) := by
        intro a
        have := OMA.dec83568_apply a 0 0
        simp only [monomial_zero_right] at this
        simp [this, OMA.embA83568, OMA.embB83568]
      have hB : ((DirectSum.coeAddMonoidHom OMA.gr83568).comp OMA.dec83568).comp
          (AddMonoidHom.inr ℚ ℚ[X]) = AddMonoidHom.inr ℚ ℚ[X] := by
        apply Polynomial.addHom_ext
        intro n c
        have := OMA.dec83568_apply 0 n c
        simp [this, OMA.embA83568, OMA.embB83568]
      refine AddMonoidHom.ext fun x => ?_
      obtain ⟨a, p⟩ := x
      have hx : ((a, p) : ℚ × ℚ[X]) = (a, 0) + (0, p) := by simp
      have hB' := DFunLike.congr_fun hB p
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.inr_apply] at hB'
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply]
      rw [hx, map_add, map_add, hA, hB'])
    (by
      apply DirectSum.addHom_ext
      rintro i ⟨⟨a, p⟩, hx1, c, hc⟩
      simp only at hc
      subst hc
      simp only [AddMonoidHom.comp_apply, DirectSum.coeAddMonoidHom_of, AddMonoidHom.id_apply]
      rw [OMA.dec83568_apply]
      by_cases hi : i = 0
      · subst hi
        rw [← map_add]
        congr 1
        apply Subtype.ext
        simp [OMA.embA83568, OMA.embB83568]
      · have ha : a = 0 := hx1 hi
        subst ha
        have h0 : OMA.embA83568 0 = 0 := map_zero _
        rw [h0, map_zero, zero_add]
        rfl)

noncomputable abbrev OMA.gradedRing83568 : GradedRing OMA.gr83568 :=
  { OMA.gradedMonoid83568, OMA.decomp83568 with }

open Polynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_83568.main) := by
  intro h
  let _ : GradedRing OMA.gr83568 := OMA.gradedRing83568
  -- the degree zero part is a quotient of `ℚ × ℚ`
  have hArt : IsArtinianRing (OMA.gr83568 0) := by
    let g : ℚ × ℚ →+* ℚ × ℚ[X] := RingHom.prodMap (RingHom.id ℚ) (C : ℚ →+* ℚ[X])
    have hg : ∀ x, g x ∈ SetLike.GradeZero.subring OMA.gr83568 := by
      intro x
      show g x ∈ OMA.gr83568 0
      rw [OMA.mem_gr83568]
      exact ⟨fun h0 => absurd rfl h0, x.2, by simp [g, monomial_zero_left]⟩
    let f : ℚ × ℚ →+* SetLike.GradeZero.subring OMA.gr83568 := g.codRestrict _ hg
    have hf : Function.Surjective f := by
      rintro ⟨⟨a, p⟩, hy⟩
      have hy' : ((a, p) : ℚ × ℚ[X]) ∈ OMA.gr83568 0 := hy
      rw [OMA.mem_gr83568] at hy'
      obtain ⟨-, c, hc⟩ := hy'
      simp only at hc
      subst hc
      refine ⟨(a, c), ?_⟩
      apply Subtype.ext
      simp [f, g, monomial_zero_left]
    exact hf.isArtinianRing
  let M1 : Ideal (ℚ × ℚ[X]) := RingHom.ker (RingHom.fst ℚ ℚ[X])
  let φ : ℚ × ℚ[X] →+* ℚ := (Polynomial.evalRingHom 0).comp (RingHom.snd ℚ ℚ[X])
  let M2 : Ideal (ℚ × ℚ[X]) := RingHom.ker φ
  let P : Ideal (ℚ × ℚ[X]) := RingHom.ker (RingHom.snd ℚ ℚ[X])
  have hM1max : M1.IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ (fun a => ⟨(a, 0), rfl⟩)
  have hM2max : M2.IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ (fun a => ⟨(0, C a), by simp [φ]⟩)
  have hPprime : P.IsPrime := RingHom.ker_isPrime _
  have hM1span : M1 = Ideal.span {((0 : ℚ), (1 : ℚ[X]))} := by
    apply le_antisymm
    · rintro ⟨a, p⟩ hx
      have ha : a = 0 := by simpa [M1, RingHom.mem_ker] using hx
      subst ha
      have : ((0 : ℚ), p) = (0, p) * ((0 : ℚ), (1 : ℚ[X])) := by simp
      rw [this]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    · rw [Ideal.span_le]
      rintro x rfl
      simp [M1, RingHom.mem_ker]
  have hM2span : M2 = Ideal.span {((1 : ℚ), (0 : ℚ[X])), ((0 : ℚ), (X : ℚ[X]))} := by
    apply le_antisymm
    · rintro ⟨a, p⟩ hx
      have hp : p.eval 0 = 0 := by simpa [M2, φ, RingHom.mem_ker] using hx
      have hdvd : (X : ℚ[X]) ∣ p := by
        rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
        exact hp
      obtain ⟨q, rfl⟩ := hdvd
      have : ((a, X * q) : ℚ × ℚ[X]) = (a, 0) * ((1 : ℚ), (0 : ℚ[X])) + (0, q) * ((0 : ℚ), (X : ℚ[X])) := by
        simp [mul_comm]
      rw [this]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    · rw [Ideal.span_le]
      rintro x hx
      rcases hx with rfl | rfl
      · simp [M2, φ, RingHom.mem_ker]
      · simp [M2, φ, RingHom.mem_ker]
  have hom1 : M1.IsHomogeneous OMA.gr83568 := by
    rw [hM1span]
    apply Ideal.homogeneous_span
    rintro x rfl
    refine ⟨0, ?_⟩
    rw [OMA.mem_gr83568]
    exact ⟨fun h0 => absurd rfl h0, 1, by simp⟩
  have hom2 : M2.IsHomogeneous OMA.gr83568 := by
    rw [hM2span]
    apply Ideal.homogeneous_span
    rintro x hx
    rcases hx with rfl | rfl
    · refine ⟨0, ?_⟩
      rw [OMA.mem_gr83568]
      exact ⟨fun h0 => absurd rfl h0, 0, by simp⟩
    · refine ⟨1, ?_⟩
      rw [OMA.mem_gr83568]
      exact ⟨fun _ => rfl, 1, by simp [monomial_one_one_eq_X]⟩
  have key := h (ℚ × ℚ[X]) OMA.gr83568 hArt M1 M2
    ⟨hom1, hM1max.ne_top, fun J _ hle hJ => (hM1max.eq_of_le hJ hle).symm⟩
    ⟨hom2, hM2max.ne_top, fun J _ hle hJ => (hM2max.eq_of_le hJ hle).symm⟩
  have _i1 : M1.IsPrime := hM1max.isPrime
  have _i2 : M2.IsPrime := hM2max.isPrime
  have h1 : M1.height = 0 := by
    rw [Ideal.height_eq_zero_iff]
    refine ⟨⟨hM1max.isPrime, bot_le⟩, ?_⟩
    rintro Q ⟨hQ, -⟩ hQM
    rw [hM1span, Ideal.span_le]
    rintro x rfl
    have h0 : ((1 : ℚ), (0 : ℚ[X])) * ((0 : ℚ), (1 : ℚ[X])) ∈ Q := by
      have : ((1 : ℚ), (0 : ℚ[X])) * ((0 : ℚ), (1 : ℚ[X])) = 0 := by simp
      rw [this]
      exact Q.zero_mem
    rcases hQ.mem_or_mem h0 with h' | h'
    · have := hQM h'
      simp [M1, RingHom.mem_ker] at this
    · exact h'
  have h2 : M2.height ≠ 0 := by
    rw [Ne, Ideal.height_eq_zero_iff]
    intro hmin
    have hle : P ≤ M2 := by
      rintro ⟨a, p⟩ hx
      have hp : p = 0 := by simpa [P, RingHom.mem_ker] using hx
      subst hp
      simp [M2, φ, RingHom.mem_ker]
    have hge : M2 ≤ P := hmin.2 ⟨hPprime, bot_le⟩ hle
    have hX : ((0 : ℚ), (X : ℚ[X])) ∈ M2 := by simp [M2, φ, RingHom.mem_ker]
    have := hge hX
    simp [P, RingHom.mem_ker] at this
  exact h2 (key ▸ h1)
