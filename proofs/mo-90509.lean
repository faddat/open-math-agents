import OMAStatements.S_mo_90509
import Mathlib

open scoped ContDiff Topology

namespace OMA.P_mo_90509
open OMA.S_mo_90509


lemma core (h : OMA.S_mo_90509.Plane → OMA.S_mo_90509.Plane) (U : Set OMA.S_mo_90509.Plane) (hU : IsOpen U) (h0U : (0:OMA.S_mo_90509.Plane) ∈ U)
    (hs : ContDiffOn ℝ ∞ h U)
    (hid : ∀ t : ℝ, ((t:ℝ), (0:ℝ)) ∈ U →
      t * (fderiv ℝ h (t, 0) (1, 0)).2 + t ^ 2 * (fderiv ℝ h (t, 0) (0, 1)).2 = 2 * (h (t, 0)).2) :
    (fderiv ℝ h 0 (1, 0)).2 = 0 ∧ (fderiv ℝ h 0 (0, 1)).2 = 0 := by
  set e : ℝ → OMA.S_mo_90509.Plane := fun t => (t, 0) with he
  have he_cont : Continuous e := by fun_prop
  have hV : ∀ᶠ t in 𝓝 (0:ℝ), e t ∈ U :=
    he_cont.continuousAt.preimage_mem_nhds (show U ∈ 𝓝 (e 0) from hU.mem_nhds h0U)
  have hcd : ∀ t, e t ∈ U → ContDiffAt ℝ ∞ h (e t) := fun t ht => hs.contDiffAt (hU.mem_nhds ht)
  set F := fderiv ℝ h with hF
  set f : ℝ → ℝ := fun t => (h (e t)).2 with hf
  set d : ℝ → ℝ := fun t => (F (e t) (1, 0)).2 with hd
  set g : ℝ → ℝ := fun t => (F (e t) (0, 1)).2 with hg
  have hFc : ∀ t, e t ∈ U → ContDiffAt ℝ ∞ F (e t) := fun t ht =>
    (hcd t ht).fderiv_right (by simp)
  have hdc : ∀ t, e t ∈ U → ContDiffAt ℝ ∞ d t := by
    intro t ht
    have h1 : ContDiffAt ℝ ∞ (fun s => F (e s)) t :=
      (hFc t ht).comp t (by fun_prop)
    exact (contDiffAt_snd.comp t (h1.clm_apply contDiffAt_const))
  have hgc : ∀ t, e t ∈ U → ContDiffAt ℝ ∞ g t := by
    intro t ht
    have h1 : ContDiffAt ℝ ∞ (fun s => F (e s)) t :=
      (hFc t ht).comp t (by fun_prop)
    exact (contDiffAt_snd.comp t (h1.clm_apply contDiffAt_const))
  have hfd : ∀ t, e t ∈ U → HasDerivAt f (d t) t := by
    intro t ht
    have h1 : HasFDerivAt h (F (e t)) (e t) :=
      ((hcd t ht).differentiableAt (by simp)).hasFDerivAt
    have h2 : HasDerivAt e ((1:ℝ), (0:ℝ)) t := (hasDerivAt_id' t).prodMk (hasDerivAt_const t 0)
    have h3 := (h1.comp_hasDerivAt t h2)
    exact (hasFDerivAt_snd.comp_hasDerivAt t h3)
  have h0e : e 0 ∈ U := h0U
  have hI : (fun t => t * d t + t^2 * g t) =ᶠ[𝓝 0] (fun t => 2 * f t) :=
    hV.mono (fun t ht => hid t ht)
  have hL : ∀ t, e t ∈ U → HasDerivAt (fun t => t * d t + t^2 * g t)
      (d t + t * deriv d t + (2 * t * g t + t^2 * deriv g t)) t := by
    intro t ht
    have hd' := ((hdc t ht).differentiableAt (by simp)).hasDerivAt
    have hg' := ((hgc t ht).differentiableAt (by simp)).hasDerivAt
    have := ((hasDerivAt_id' t).mul hd').add ((hasDerivAt_pow 2 t).mul hg')
    exact this.congr_deriv (by ring)
  have hJ : (fun t => t * deriv d t + 2 * t * g t + t^2 * deriv g t) =ᶠ[𝓝 0] d := by
    filter_upwards [hI.deriv, hV] with t h1 ht
    rw [(hL t ht).deriv, ((hfd t ht).const_mul 2).deriv] at h1
    linarith
  have d0 : d 0 = 0 := by
    have := hJ.eq_of_nhds
    simp at this
    linarith
  have hdd : ContDiffAt ℝ ∞ (deriv d) 0 :=
    ((hdc 0 h0e).fderiv_right (by simp)).clm_apply contDiffAt_const
  have hgg : ContDiffAt ℝ ∞ (deriv g) 0 :=
    ((hgc 0 h0e).fderiv_right (by simp)).clm_apply contDiffAt_const
  have A1 := (hdd.differentiableAt (by simp)).hasDerivAt
  have A2 := (hgg.differentiableAt (by simp)).hasDerivAt
  have A0 := ((hgc 0 h0e).differentiableAt (by simp)).hasDerivAt
  have K : HasDerivAt (fun t => t * deriv d t + 2 * t * g t + t^2 * deriv g t)
      (deriv d 0 + 2 * g 0) 0 := by
    have := (((hasDerivAt_id' (0:ℝ)).mul A1).add (((hasDerivAt_id' (0:ℝ)).const_mul 2).mul A0)).add
      ((hasDerivAt_pow 2 (0:ℝ)).mul A2)
    exact this.congr_deriv (by ring)
  have := hJ.deriv_eq
  rw [K.deriv] at this
  exact ⟨d0, (by linarith : g 0 = 0)⟩

noncomputable def φ0 (p : Plane) : ℝ := p.1^2 * (1/2 + p.2) + p.2^2

lemma hasF (p : Plane) : HasFDerivAt φ0
    ((p.1 + 2*p.1*p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
     (2*p.2 + p.1^2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (p := p) (E := ℝ) (F := ℝ))
  have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := p) (E := ℝ) (F := ℝ))
  have := ((h1.pow 2).mul (h2.const_add (1/2))).add (h2.pow 2)
  refine this.congr_fderiv ?_
  ext <;> simp <;> ring

lemma grad_eq : grad φ0 = fun p => (p.1 + 2*p.1*p.2, 2*p.2 + p.1^2) := by
  funext p
  simp [grad, (hasF p).fderiv]

lemma localMin : IsLocalMin φ0 0 := by
  have : ∀ᶠ p : Plane in nhds 0, |p.2| < 1/2 := by
    have hc : Continuous fun p : Plane => |p.2| := by fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (by simp))
  filter_upwards [this] with p hp
  have h := abs_lt.1 hp
  simp only [φ0, Prod.fst_zero, Prod.snd_zero]
  nlinarith [sq_nonneg p.2, mul_nonneg (sq_nonneg p.1) (by linarith : (0:ℝ) ≤ 1/2 + p.2)]

noncomputable def M : Plane →L[ℝ] Plane :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((2:ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)

lemma M_apply (v : Plane) : M v = (v.1, 2 * v.2) := by
  simp [M]

lemma gradD : fderiv ℝ (grad φ0) 0 = M := by
  rw [grad_eq]
  have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (p := (0:Plane)) (E := ℝ) (F := ℝ))
  have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := (0:Plane)) (E := ℝ) (F := ℝ))
  have hA := h1.add ((h1.const_mul 2).mul h2)
  have hB := (h2.const_mul 2).add (h1.pow 2)
  have := hA.prodMk hB
  refine HasFDerivAt.fderiv (this.congr_fderiv ?_)
  ext <;> simp [M]

end OMA.P_mo_90509

open OMA.P_mo_90509 in
theorem OMA.solution : type_of% @OMA.S_mo_90509.main := by
  refine ⟨φ0, by unfold φ0; fun_prop, localMin, ?_, ?_⟩
  · rw [gradD]
    constructor
    · intro v w hvw
      rw [M_apply, M_apply] at hvw
      simp only [Prod.mk.injEq] at hvw
      exact Prod.ext hvw.1 (by linarith [hvw.2])
    · intro w
      exact ⟨(w.1, w.2 / 2), by rw [M_apply]; ext <;> simp; ring⟩
  · rintro ⟨U, h, hU, h0U, hs, _, hbij, hid⟩
    rw [gradD, grad_eq] at hid
    have key := core h U hU h0U hs (by
      intro t ht
      have := congrArg Prod.snd (hid (t, 0) ht)
      have hv : ((t + 2 * t * 0, 2 * 0 + t ^ 2) : OMA.S_mo_90509.Plane) =
          t • ((1:ℝ), (0:ℝ)) + t ^ 2 • ((0:ℝ), (1:ℝ)) := by ext <;> simp
      simp only at this
      rw [hv, map_add, map_smul, map_smul, M_apply] at this
      simpa using this)
    obtain ⟨v, hv⟩ := hbij.2 ((0:ℝ), (1:ℝ))
    have hv' : v = v.1 • ((1:ℝ), (0:ℝ)) + v.2 • ((0:ℝ), (1:ℝ)) := by ext <;> simp
    rw [hv', map_add, map_smul, map_smul] at hv
    have := congrArg Prod.snd hv
    simp [key.1, key.2] at this
