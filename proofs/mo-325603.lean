import OMAStatements.S_mo_325603
import Mathlib

open MeasureTheory OMA.S_mo_325603 in
theorem OMA.m325_cube {ι : Type} [Fintype ι] (x : ι → ℝ) (hx : ∀ i, |x i| ≤ 1) :
    x ∈ convexHull ℝ (Set.univ.pi (fun _ : ι => ({-1, 1} : Set ℝ))) := by
  rw [convexHull_pi]
  intro i _
  rw [convexHull_pair, segment_eq_Icc (by norm_num)]
  exact abs_le.mp (hx i)

open MeasureTheory OMA.S_mo_325603 in
theorem OMA.m325_sign (b : Bool) : signValue b = -1 ∨ signValue b = 1 := by
  cases b <;> simp [signValue]

open MeasureTheory OMA.S_mo_325603 in
theorem OMA.m325_point {ι κ : Type} [Fintype ι] [Fintype κ] (x : ι → ℝ) (y : κ → ℝ)
    (hx : ∀ i, |x i| ≤ 1) (hy : ∀ j, |y j| ≤ 1) :
    (fun ij : ι × κ => x ij.1 * y ij.2) ∈ convexHull ℝ (signProducts ι κ) := by
  set H := convexHull ℝ (signProducts ι κ)
  have hsv : ∀ (s : ℝ), (s = -1 ∨ s = 1) → ∃ b : Bool, signValue b = s := by
    intro s hs
    rcases hs with rfl | rfl
    · exact ⟨false, by simp [signValue]⟩
    · exact ⟨true, by simp [signValue]⟩
  -- step 1: sign vector times sign vector
  have h0 : ∀ s ∈ Set.univ.pi (fun _ : ι => ({-1, 1} : Set ℝ)),
      ∀ t ∈ Set.univ.pi (fun _ : κ => ({-1, 1} : Set ℝ)),
      (fun ij : ι × κ => s ij.1 * t ij.2) ∈ H := by
    intro s hs t ht
    apply subset_convexHull
    have hs' : ∀ i, ∃ b : Bool, signValue b = s i := fun i => hsv _ (by
      have := hs i (Set.mem_univ i); simpa [or_comm] using this)
    have ht' : ∀ j, ∃ b : Bool, signValue b = t j := fun j => hsv _ (by
      have := ht j (Set.mem_univ j); simpa [or_comm] using this)
    choose a ha using hs'
    choose b hb using ht'
    exact ⟨(a, b), funext fun ij => by simp [ha, hb]⟩
  -- step 2: hull in the first factor
  have h1 : ∀ t ∈ Set.univ.pi (fun _ : κ => ({-1, 1} : Set ℝ)),
      ∀ u ∈ convexHull ℝ (Set.univ.pi (fun _ : ι => ({-1, 1} : Set ℝ))),
      (fun ij : ι × κ => u ij.1 * t ij.2) ∈ H := by
    intro t ht
    have hconv : Convex ℝ {u : ι → ℝ | (fun ij : ι × κ => u ij.1 * t ij.2) ∈ H} := by
      intro u hu v hv a b ha hb hab
      have := convex_convexHull ℝ (signProducts ι κ) hu hv ha hb hab
      simp only [Set.mem_setOf_eq]
      convert this using 1
      funext ij
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    exact convexHull_min (fun s hs => h0 s hs t ht) hconv
  -- step 3: hull in the second factor
  have hu := OMA.m325_cube x hx
  have hconv : Convex ℝ {v : κ → ℝ | (fun ij : ι × κ => x ij.1 * v ij.2) ∈ H} := by
    intro u hu v hv a b ha hb hab
    have := convex_convexHull ℝ (signProducts ι κ) hu hv ha hb hab
    simp only [Set.mem_setOf_eq]
    convert this using 1
    funext ij
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  exact convexHull_min (fun t ht => h1 t ht x hu) hconv (OMA.m325_cube y hy)

open MeasureTheory OMA.S_mo_325603 in
theorem OMA.solution : type_of% @OMA.S_mo_325603.main := by
  intro ι κ _ _ C
  constructor
  · rintro ⟨Ω, m, μ, hμ, X, Y, hXm, hYm, hX, hY, hC⟩
    set F : Ω → (ι × κ → ℝ) := fun ω ij => X ij.1 ω * Y ij.2 ω with hF
    have hFi : ∀ ij : ι × κ, Integrable (fun ω => F ω ij) μ := by
      intro ij
      refine Integrable.of_bound ((hXm ij.1).mul (hYm ij.2)).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun ω => ?_)
      simp only [hF, Real.norm_eq_abs, abs_mul]
      have := hX ij.1 ω
      have := hY ij.2 ω
      nlinarith [abs_nonneg (X ij.1 ω), abs_nonneg (Y ij.2 ω)]
    have hCF : C = ∫ ω, F ω ∂μ := by
      funext ij
      rw [eval_integral hFi ij]
      exact hC ij.1 ij.2
    rw [hCF]
    have hfin : (signProducts ι κ).Finite := Set.finite_range _
    apply Convex.integral_mem (convex_convexHull ℝ _) (hfin.isCompact_convexHull ℝ).isClosed
    · exact Filter.Eventually.of_forall fun ω =>
        OMA.m325_point (fun i => X i ω) (fun j => Y j ω) (fun i => hX i ω) (fun j => hY j ω)
    · exact integrable_pi_iff.mpr hFi
  · intro hC
    obtain ⟨T, hT, w, z, hw0, hw1, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hC
    choose ab hab using hz
    let _ : MeasurableSpace T := ⊤
    have : MeasurableSingletonClass T := ⟨fun _ => trivial⟩
    let μ : Measure T := ∑ t, ENNReal.ofReal (w t) • Measure.dirac t
    have hμ : IsProbabilityMeasure μ := by
      constructor
      simp only [μ, Measure.coe_finset_sum, Finset.sum_apply, Measure.smul_apply,
        Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun t _ => hw0 t), hw1, ENNReal.ofReal_one]
    refine ⟨T, ⊤, μ, hμ, fun i t => signValue ((ab t).1 i), fun j t => signValue ((ab t).2 j),
      fun i => measurable_from_top, fun j => measurable_from_top, ?_, ?_, ?_⟩
    · intro i t; show |signValue ((ab t).1 i)| ≤ 1
      rcases OMA.m325_sign ((ab t).1 i) with h | h <;> rw [h] <;> norm_num
    · intro j t; show |signValue ((ab t).2 j)| ≤ 1
      rcases OMA.m325_sign ((ab t).2 j) with h | h <;> rw [h] <;> norm_num
    · intro i j
      have hint : ∀ t ∈ (Finset.univ : Finset T), Integrable
          (fun s => signValue ((ab s).1 i) * signValue ((ab s).2 j))
          (ENNReal.ofReal (w t) • Measure.dirac t) := fun t _ =>
        (Integrable.of_finite (μ := Measure.dirac t)).smul_measure ENNReal.ofReal_ne_top
      simp only [μ]
      rw [integral_finsetSum_measure hint]
      simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw0 _), smul_eq_mul]
      rw [← hsum, Finset.sum_apply]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [Pi.smul_apply, ← hab t, smul_eq_mul]
