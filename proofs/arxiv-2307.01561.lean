import OMAStatements.S_arxiv_2307_01561
import Mathlib

theorem prop_lemma {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (φ ψ : E →L[ℝ] ℝ)
    (h : ∀ v, φ v = 0 ↔ ψ v = 0) (w : E) (hw : φ w ≠ 0) :
    ∀ v, (ψ w / φ w) * φ v = ψ v := by
  intro v
  have h1 : φ (v - (φ v / φ w) • w) = 0 := by
    simp only [map_sub, map_smul, smul_eq_mul]; field_simp; ring
  have h2 := (h _).1 h1
  simp only [map_sub, map_smul, smul_eq_mul] at h2
  have h3 : ψ v = φ v / φ w * ψ w := by linarith
  rw [h3]; field_simp

open scoped Manifold ContDiff in
open Bundle Manifold in
theorem OMA.solution : type_of% @OMA.S_arxiv_2307_01561.main := by
  intro E F M N _ _ _ _ _ _ _ _ _ _ _ _ α β i hi hker
  classical
  have hw : ∀ x : M, ∃ v : E, α.covector x v ≠ 0 := by
    intro x
    by_contra hc
    push Not at hc
    exact α.nonzero x (ContinuousLinearMap.ext hc)
  let γ : M → E →L[ℝ] ℝ := fun x => (β.covector (i x)).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) i x)
  have hk : ∀ x v, α.covector x v = 0 ↔ γ x v = 0 := fun x v => hker x v
  let f : M → ℝ := fun x => γ x (hw x).choose / α.covector x (hw x).choose
  have hf : ∀ x v, α.covector x v ≠ 0 → f x = γ x v / α.covector x v := by
    intro x v hv
    have h1 := prop_lemma (α.covector x) (γ x) (hk x) _ (hw x).choose_spec v
    show γ x (hw x).choose / α.covector x (hw x).choose = _
    rw [← h1]; field_simp
  have hfs : ∀ x, f x • α.covector x = γ x := by
    intro x
    ext v
    have h1 := prop_lemma (α.covector x) (γ x) (hk x) _ (hw x).choose_spec v
    simpa [smul_eq_mul] using h1
  refine ⟨f, ?_, ?_, hfs⟩
  · intro x0
    have hic : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ i := hi.contMDiff
    have htan := hic.contMDiff_tangentMap (m := ∞) (by simp)
    have hγs : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
        (fun p : TangentBundle 𝓘(ℝ, E) M => γ p.proj p.snd) :=
      β.smooth.comp htan
    let e := trivializationAt E (TangentSpace 𝓘(ℝ, E) (M := M)) x0
    have hx0 : x0 ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x0
    obtain ⟨v0, hv0⟩ := hw x0
    let w0 : E := (e ⟨x0, v0⟩).2
    let σ : M → TangentBundle 𝓘(ℝ, E) M := fun x => ⟨x, e.symm x w0⟩
    have hσ : ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ σ x0 := by
      rw [e.contMDiffAt_section_iff hx0]
      apply (contMDiffAt_const (c := w0)).congr_of_eventuallyEq
      filter_upwards [e.open_baseSet.mem_nhds hx0] with x hx
      rw [e.apply_mk_symm hx]
    have hσ0 : e.symm x0 w0 = v0 := e.symm_apply_apply_mk hx0 v0
    have hA := α.smooth.contMDiffAt.comp x0 hσ
    have hG := hγs.contMDiffAt.comp x0 hσ
    have hne : (fun p : TangentBundle 𝓘(ℝ, E) M => α.covector p.proj p.snd) (σ x0) ≠ 0 := by
      show α.covector x0 (e.symm x0 w0) ≠ 0
      rw [hσ0]; exact hv0
    have := hG.div₀ hA hne
    apply this.congr_of_eventuallyEq
    have hcont := hA.continuousAt
    filter_upwards [hcont.eventually_ne hne] with x hx
    exact hf x _ hx
  · intro x hx
    obtain ⟨v, hv⟩ := hw x
    rw [hf x v hv] at hx
    rcases div_eq_zero_iff.mp hx with h | h
    · exact hv ((hk x v).2 h)
    · exact hv h
