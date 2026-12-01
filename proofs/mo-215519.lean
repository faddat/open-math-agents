import OMAStatements.S_mo_215519
import Mathlib

namespace OMA.P215519

open OMA.S_mo_215519 Polynomial

variable (R : Type*) [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] (m : M)

/-- The element `c + T d` of `B[T]` attached to a pair `(c, d)`. -/
noncomputable def Gp (p : OtherPolynomials R m × OtherPolynomials R m) :
    Polynomial (OtherPolynomials R m) :=
  C p.1 + X * C p.2

lemma Gp_sub (p q : OtherPolynomials R m × OtherPolynomials R m) :
    Gp R m (p - q) = Gp R m p - Gp R m q := by
  simp only [Gp, Prod.fst_sub, Prod.snd_sub, map_sub]; ring

/-- The ideal of relations. -/
noncomputable def J : Ideal (Polynomial (OtherPolynomials R m)) :=
  Ideal.span (Set.range fun i : RelationIndex R M => Gp R m (relation R m i))

lemma rel_mem (i : RelationIndex R M) : Gp R m (relation R m i) ∈ J R m :=
  Ideal.subset_span ⟨i, rfl⟩

noncomputable def Φ : SymmetricAlgebra R M →ₐ[R] (Polynomial (OtherPolynomials R m) ⧸ J R m) :=
  SymmetricAlgebra.lift
  { toFun := fun x => Ideal.Quotient.mk (J R m) (Gp R m (generator R m x))
    map_add' := fun x y => by
      have h := rel_mem R m (Sum.inl (x, y))
      simp only [relation, Gp_sub] at h
      rw [← sub_eq_zero, ← map_add, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      convert h using 1
      ring
    map_smul' := fun r x => by
      have h := rel_mem R m (Sum.inr (r, x))
      simp only [relation, Gp_sub] at h
      rw [RingHom.id_apply, Algebra.smul_def, ← sub_eq_zero, ← Ideal.Quotient.mk_algebraMap,
        ← map_mul, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      convert h using 1
      simp only [Gp, map_mul, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
      ring }

lemma Φ_ι (x : M) : Φ R m (SymmetricAlgebra.ι R M x) =
    Ideal.Quotient.mk (J R m) (Gp R m (generator R m x)) := by
  simp [Φ]

lemma E_gen (x : M) :
    evaluate R m (generator R m x).1 + SymmetricAlgebra.ι R M m * evaluate R m (generator R m x).2 =
      SymmetricAlgebra.ι R M x := by
  classical
  unfold generator
  by_cases hx : x = m
  · subst hx; simp
  · simp [hx, evaluate]

lemma E_rel (i : RelationIndex R M) :
    evaluate R m (relation R m i).1 +
      SymmetricAlgebra.ι R M m * evaluate R m (relation R m i).2 = 0 := by
  rcases i with ⟨x, y⟩ | ⟨r, x⟩
  · simp only [relation, Prod.fst_sub, Prod.snd_sub, map_sub]
    have h1 := E_gen R m (x + y)
    have h2 := E_gen R m x
    have h3 := E_gen R m y
    rw [map_add] at h1
    linear_combination h1 - h2 - h3
  · simp only [relation, Prod.fst_sub, Prod.snd_sub, map_sub, map_mul]
    have h1 := E_gen R m (r • x)
    have h2 := E_gen R m x
    rw [map_smul, Algebra.smul_def] at h1
    have hC : evaluate R m (MvPolynomial.C r) = algebraMap R (SymmetricAlgebra R M) r := by
      simp [evaluate]
    rw [hC]
    linear_combination h1 - algebraMap R (SymmetricAlgebra R M) r * h2

noncomputable def ev : Polynomial (OtherPolynomials R m) →+* SymmetricAlgebra R M :=
  Polynomial.eval₂RingHom (evaluate R m).toRingHom (SymmetricAlgebra.ι R M m)

lemma ev_Gp (p : OtherPolynomials R m × OtherPolynomials R m) :
    ev R m (Gp R m p) = evaluate R m p.1 + SymmetricAlgebra.ι R M m * evaluate R m p.2 := by
  simp [ev, Gp]
  ring

lemma J_le : J R m ≤ RingHom.ker (ev R m) := by
  rw [J, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  rw [SetLike.mem_coe, RingHom.mem_ker, ev_Gp]
  exact E_rel R m i

noncomputable def Ψ : (Polynomial (OtherPolynomials R m) ⧸ J R m) →+* SymmetricAlgebra R M :=
  Ideal.Quotient.lift (J R m) (ev R m) (fun a ha => J_le R m ha)

lemma ΨΦ (a : SymmetricAlgebra R M) : Ψ R m (Φ R m a) = a := by
  induction a using SymmetricAlgebra.induction with
  | algebraMap r =>
    rw [AlgHom.commutes, ← Ideal.Quotient.mk_algebraMap]
    simp [Ψ, ev, evaluate, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
  | ι x =>
    rw [Φ_ι]
    show ev R m (Gp R m (generator R m x)) = _
    rw [ev_Gp]
    exact E_gen R m x
  | mul a b ha hb => rw [map_mul, map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

theorem solution : type_of% @OMA.S_mo_215519.main := by
  intro R _ M _ _ m a
  constructor
  · intro h
    obtain ⟨P, hP⟩ := Ideal.Quotient.mk_surjective (I := J R m) (Φ R m a)
    have hm : Φ R m (SymmetricAlgebra.ι R M m) = Ideal.Quotient.mk (J R m) X := by
      rw [Φ_ι]
      congr 1
      simp [Gp, generator]
    have hPX : P * X ∈ J R m := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, hP, ← hm, ← map_mul, h, map_zero]
    rw [J, Ideal.span, Finsupp.mem_span_range_iff_exists_finsupp] at hPX
    obtain ⟨c, hc⟩ := hPX
    set g := fun i : RelationIndex R M => Gp R m (relation R m i)
    refine ⟨c.support, fun i => (c i).coeff 0, ?_, ?_⟩
    · -- constant coefficients
      have h0 := congrArg (fun p => Polynomial.coeff p 0) hc
      simp only [Finsupp.sum, Polynomial.finsetSum_coeff, smul_eq_mul, Polynomial.mul_coeff_zero,
        Polynomial.coeff_X_zero, mul_zero] at h0
      simp only [Gp, Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_X_mul_zero,
        add_zero] at h0
      exact h0
    · -- the decomposition
      have hsum0 : ∑ i ∈ c.support, (c i).coeff 0 * (relation R m i).1 = 0 := by
        have h0 := congrArg (fun p => Polynomial.coeff p 0) hc
        simp only [Finsupp.sum, Polynomial.finsetSum_coeff, smul_eq_mul, Polynomial.mul_coeff_zero,
          Polynomial.coeff_X_zero, mul_zero] at h0
        simp only [Gp, Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_X_mul_zero,
          add_zero] at h0
        exact h0
      set rest := ∑ i ∈ c.support, (c i).divX * g i with hrest
      have hdec1 : ∑ i ∈ c.support, c i * g i = ∑ i ∈ c.support,
          (C ((c i).coeff 0 * (relation R m i).1) +
            X * (C ((c i).coeff 0 * (relation R m i).2) + (c i).divX * g i)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        conv_lhs => rw [← Polynomial.X_mul_divX_add (c i)]
        simp only [g, Gp, map_mul]
        ring
      have hdec : ∑ i ∈ c.support, c i * g i =
          C (∑ i ∈ c.support, (c i).coeff 0 * (relation R m i).1) +
            X * (C (∑ i ∈ c.support, (c i).coeff 0 * (relation R m i).2) + rest) := by
        rw [hdec1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, map_sum,
          map_sum, hrest]
      rw [hsum0, map_zero, zero_add] at hdec
      have hc' : P * X = ∑ i ∈ c.support, c i * g i := by
        rw [← hc]; simp [Finsupp.sum, g]
      rw [hdec, mul_comm] at hc'
      have hPeq : P = C (∑ i ∈ c.support, (c i).coeff 0 * (relation R m i).2) + rest := by
        rw [mul_comm X] at hc'
        refine Polynomial.ext fun n => ?_
        have := congrArg (fun p => Polynomial.coeff p (n + 1)) hc'
        simpa [Polynomial.coeff_mul_X] using this
      have hrest0 : ev R m rest = 0 := by
        rw [hrest, map_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [map_mul]
        have : ev R m (g i) = 0 := by
          simp only [g]; rw [ev_Gp]; exact E_rel R m i
        rw [this, mul_zero]
      calc a = Ψ R m (Φ R m a) := (ΨΦ R m a).symm
        _ = ev R m P := by rw [← hP]; rfl
        _ = _ := by
          rw [hPeq, map_add, hrest0, add_zero]
          simp [ev]
  · rintro ⟨s, b, hb0, rfl⟩
    have key : ∀ i, evaluate R m (relation R m i).2 * SymmetricAlgebra.ι R M m =
        -evaluate R m (relation R m i).1 := by
      intro i
      have := E_rel R m i
      linear_combination this
    rw [map_sum, Finset.sum_mul]
    have : ∑ i ∈ s, evaluate R m (b i * (relation R m i).2) * SymmetricAlgebra.ι R M m =
        -evaluate R m (∑ i ∈ s, b i * (relation R m i).1) := by
      rw [map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, mul_assoc, key, map_mul, mul_neg]
    rw [this, hb0, map_zero, neg_zero]

end OMA.P215519

theorem OMA.solution : type_of% @OMA.S_mo_215519.main := OMA.P215519.solution
