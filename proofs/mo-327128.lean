import OMAStatements.S_mo_327128
import Mathlib

namespace OMA.P_mo_327128

abbrev V := Fin 2 → ℂ

noncomputable def ω : V →ₗ[ℂ] V →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun x y => x 0 * y 1 - x 1 * y 0)
    (by intros; simp; ring) (by intros; simp; ring)
    (by intros; simp; ring) (by intros; simp; ring)

lemma ω_apply (x y : V) : ω x y = x 0 * y 1 - x 1 * y 0 := rfl

def L : Submodule ℂ V := LinearMap.ker (LinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1)

lemma mem_L (v : V) : v ∈ L ↔ v 1 = 0 := by
  simp [L]

noncomputable def F (i : ℤ) : Submodule ℂ V :=
  if i ≤ -1 then ⊤ else if i = 0 then L else ⊥

end OMA.P_mo_327128

open OMA.P_mo_327128 in
theorem OMA.solution : type_of% @OMA.S_mo_327128.main := by
  intro h
  have key := h V ω 1 0 0 1 F
    (by intro x y; simp only [ω_apply]; ring)
    (by
      intro x hx
      have h1 := hx (Pi.single 1 1)
      have h0 := hx (Pi.single 0 1)
      simp [ω_apply] at h1 h0
      funext j; fin_cases j <;> simp [h1, h0])
    (by intro g x y; simp)
    (by
      intro v l
      refine ⟨MvPolynomial.C (l v), ?_⟩
      intro g; simp)
    (by
      intro v l
      simp only [MonoidHom.one_apply, LinearEquiv.coe_one, id, LinearMap.zero_apply, map_zero]
      exact ⟨hasDerivAt_const _ _, hasDerivAt_const _ _⟩)
    (by simp [F]) (by simp [F])
    (by
      intro i hi1 hi2
      have : i = -1 ∨ i = 0 := by omega
      rcases this with rfl | rfl <;> simp [F])
    (by
      intro i hi1 hi2 v
      have : i = -1 ∨ i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl | rfl
      · simp only [F]; norm_num
        constructor
        · rintro rfl w; simp [ω_apply]
        · intro hw
          have h1 := hw (Pi.single 1 1)
          have h0 := hw (Pi.single 0 1)
          simp [ω_apply] at h1 h0
          funext j; fin_cases j <;> simp [h1, h0]
      · simp only [F]; norm_num
        rw [mem_L]
        constructor
        · intro hv w hw; rw [mem_L] at hw; simp [ω_apply, hv, hw]
        · intro hw
          have := hw (Pi.single 0 1) (by rw [mem_L]; simp)
          simpa [ω_apply] using this
      · simp [F])
    (by intro i _ _ v _; simp)
    (by intro i _ _ v _; simp)
    (-1) (by simp) (by simp)
  obtain ⟨_, hsurj⟩ := key
  have hmem : (Pi.single 0 1 : V) ∈ F (-1) := by simp [F]
  obtain ⟨z, hz⟩ := hsurj (Submodule.Quotient.mk ⟨Pi.single 1 1, by simp [F]⟩)
  simp only [Submodule.mkQ_apply, Submodule.Quotient.eq] at hz
  have hz1 : z.1 ∈ L := by
    have := z.2.2
    simpa [F] using this
  have hd : z.1 - Pi.single 1 1 ∈ L := by
    rw [Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_sub] at hz
    have e : F (-1 + 1) = L := by simp [F]
    rw [e] at hz
    exact hz
  rw [mem_L] at hz1 hd
  simp [hz1] at hd
