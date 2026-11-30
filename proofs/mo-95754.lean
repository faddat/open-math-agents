import OMAStatements.S_mo_95754
import Mathlib

open Bundle Topology

namespace OMA.P95754

noncomputable section

abbrev Hs := lp (fun _ : ℕ => ℝ) 2

lemma not_fd : ¬ FiniteDimensional ℝ Hs := by
  intro h
  let b : HilbertBasis ℕ ℝ Hs := default
  have hli := b.orthonormal.linearIndependent
  have : Finite ℕ := hli.finite
  exact not_finite ℕ

instance : TopologicalSpace.SeparableSpace Hs := by
  let b : HilbertBasis ℕ ℝ Hs := default
  have h1 : TopologicalSpace.IsSeparable (Set.range b) := (Set.countable_range b).isSeparable
  have h3 := (h1.span (R := ℝ)).closure
  have hc : closure (Submodule.span ℝ (Set.range b) : Set Hs) = Set.univ := by
    have := b.dense_span
    rw [← Submodule.topologicalClosure_coe, this]
    rfl
  rw [hc] at h3
  exact TopologicalSpace.isSeparable_univ_iff.mp h3


def prodTriv {X B I : Type*} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace I]
    {f : X → B} (t : Trivialization I f) (K : Type*) [TopologicalSpace K] :
    Trivialization (I × K) (fun e : X × K => f e.1) where
  toOpenPartialHomeomorph :=
    (t.toOpenPartialHomeomorph.prod (OpenPartialHomeomorph.refl K)).transHomeomorph
      (Homeomorph.prodAssoc B I K)
  baseSet := t.baseSet
  open_baseSet := t.open_baseSet
  source_eq := by ext ⟨x, k⟩; simp [t.source_eq]
  target_eq := by ext ⟨b, i, k⟩; simp [t.target_eq, Homeomorph.prodAssoc]
  proj_toFun := by
    rintro ⟨x, k⟩ hx
    simp at hx ⊢
    exact t.proj_toFun x hx

def sq : Circle → Circle := fun z => z ^ 2

lemma sq_cov : IsCoveringMap sq := (Circle.isQuotientCoveringMap_npow 2).isCoveringMap

lemma sq_surj : Function.Surjective sq := (Circle.isQuotientCoveringMap_npow 2).surjective

lemma eq_or_neg {v w : Circle} (h : v ^ 2 = w ^ 2) : v = w ∨ v = -w := by
  have h' : ((v : ℂ)) ^ 2 = (w : ℂ) ^ 2 := by
    have := congrArg (fun z : Circle => (z : ℂ)) h
    simpa using this
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h' with h1 | h1
  · left; exact Circle.coe_inj.mp h1
  · right; apply Circle.coe_inj.mp; simpa using h1

lemma neg_ne (w : Circle) : -w ≠ w := by
  intro h
  have := congrArg (fun z : Circle => (z : ℂ)) h
  simp at this
  exact Circle.coe_ne_zero w (by linear_combination -this / 2)

def fibEquiv (b w : Circle) (hw : sq w = b) : (sq ⁻¹' {b}) ≃ (PUnit.{1} ⊕ PUnit.{1}) := by
  classical
  exact
  { toFun := fun v => if v.1 = w then Sum.inl PUnit.unit else Sum.inr PUnit.unit
    invFun := Sum.elim (fun _ => ⟨w, hw⟩)
      (fun _ => ⟨-w, by simp only [Set.mem_preimage, Set.mem_singleton_iff, sq, neg_sq] at hw ⊢; exact hw⟩)
    left_inv := by
      rintro ⟨v, hv⟩
      by_cases h : v = w
      · subst h; simp
      · have hv' : v ^ 2 = w ^ 2 := by
          simp only [Set.mem_preimage, Set.mem_singleton_iff, sq] at hv hw
          rw [hv, hw]
        rcases eq_or_neg hv' with h1 | h1
        · exact absurd h1 h
        · subst h1; simp [neg_ne w]
    right_inv := by
      rintro (u | u)
      · simp
      · simp [neg_ne w] }

def fiberHom (b w : Circle) (hw : sq w = b) [DiscreteTopology (sq ⁻¹' {b})] :
    (sq ⁻¹' {b}) × Hs ≃ₜ Hs ⊕ Hs :=
  ((((fibEquiv b w hw).toHomeomorphOfDiscrete).prodCongr (Homeomorph.refl Hs)).trans
    (Homeomorph.sumProdDistrib)).trans
    (Homeomorph.sumCongr (Homeomorph.punitProd Hs) (Homeomorph.punitProd Hs))

lemma triv (b : Circle) : ∃ e : Trivialization (Hs ⊕ Hs) (fun z : Circle × Hs => sq z.1),
    b ∈ e.baseSet := by
  obtain ⟨w, hw⟩ := sq_surj b
  have hc := sq_cov b
  have : Nonempty (sq ⁻¹' {b}) := ⟨⟨w, hw⟩⟩
  have : DiscreteTopology (sq ⁻¹' {b}) := hc.discreteTopology_fiber
  exact ⟨(prodTriv hc.toTrivialization Hs).transFiberHomeomorph (fiberHom b w hw),
    hc.mem_toTrivialization_baseSet⟩

theorem not_triv (h : Circle × Hs ≃ₜ Circle × (Hs ⊕ Hs)) : False := by
  let s : Set (Circle × Hs) := h ⁻¹' (Prod.snd ⁻¹' Set.range Sum.inl)
  have hs : IsClopen s :=
    (isClopen_range_inl.preimage continuous_snd).preimage h.continuous
  rcases isClopen_iff.mp hs with h0 | h1
  · have : h.symm (1, Sum.inl 0) ∈ s := by simp [s]
    rw [h0] at this; exact this
  · have : h.symm (1, Sum.inr 0) ∈ s := by rw [h1]; trivial
    simp [s] at this

end

end OMA.P95754

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_95754.main) := by
  intro hmain
  obtain ⟨h, -⟩ := hmain (EuclideanSpace ℝ (Fin 1)) OMA.P95754.Hs Circle
    (OMA.P95754.Hs ⊕ OMA.P95754.Hs) (Circle × OMA.P95754.Hs)
    (fun z => OMA.P95754.sq z.1) OMA.P95754.not_fd
    ((continuous_pow 2).comp continuous_fst)
    (fun b => by
      obtain ⟨w, hw⟩ := OMA.P95754.sq_surj b
      exact ⟨(w, 0), hw⟩)
    OMA.P95754.triv
  exact OMA.P95754.not_triv h
