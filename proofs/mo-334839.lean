import OMAStatements.S_mo_334839
import Mathlib

/-!
Counterexample: F = ZMod 2 and A = F[e]/(e^2), the dual numbers, with s(a + b e) = b.
s is nondegenerate, and the only F-algebra automorphism of A is the identity (it must send e to a
nonzero square-zero element, and e is the only one), so s is invariant. Over K = GaloisField 2 2,
pick t not 0 or 1: the K-algebra automorphism of K (x) A sending 1 (x) e to t (x) e moves the
value of the base-changed s on 1 (x) e from 1 to t.
-/

open scoped TensorProduct DualNumber

namespace OMA.Cool8_334839

abbrev F2 := ZMod 2
abbrev A := DualNumber F2

instance : FiniteDimensional F2 A := inferInstanceAs (Module.Finite F2 (F2 × F2))

def s : A →ₗ[F2] F2 where
  toFun x := x.snd
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma s_apply (x : A) : s x = x.snd := rfl

lemma left_nd (x : A) (h : ∀ y : A, s (x * y) = 0) : x = 0 := by
  have h1 := h 1
  have h2 := h DualNumber.eps
  simp [s_apply] at h1 h2
  exact TrivSqZeroExt.ext h2 h1

lemma inv_s (φ : A ≃ₐ[F2] A) : s.comp φ.toLinearMap = s := by
  have hw : φ DualNumber.eps = DualNumber.eps := by
    set w := φ DualNumber.eps with hw
    have h0 : w * w = 0 := by
      rw [hw, ← map_mul, DualNumber.eps_mul_eps, map_zero]
    have hf : w.fst = 0 := by
      have := congrArg TrivSqZeroExt.fst h0
      simpa using this
    have hne : w ≠ 0 := by
      intro h
      have : (DualNumber.eps : A) = 0 := φ.injective (by rw [← hw, h, map_zero])
      have := congrArg TrivSqZeroExt.snd this
      simp at this
    have hs : w.snd = 1 := by
      have : w.snd ≠ 0 := fun h => hne (TrivSqZeroExt.ext (by simpa using hf) (by simpa using h))
      revert this
      generalize w.snd = c
      revert c
      decide
    exact TrivSqZeroExt.ext (by simpa using hf) (by simpa using hs)
  have hid : (φ : A →ₐ[F2] A) = AlgHom.id F2 A := DualNumber.algHom_ext (by simpa using hw)
  ext x
  have := DFunLike.congr_fun hid x
  simp only [AlgEquiv.coe_toAlgHom, AlgHom.id_apply] at this
  simp [this]

abbrev K := GaloisField 2 2

noncomputable def g (t : K) : A →ₐ[F2] K ⊗[F2] A :=
  DualNumber.lift ⟨(Algebra.ofId F2 (K ⊗[F2] A), t ⊗ₜ DualNumber.eps), by
    constructor
    · rw [Algebra.TensorProduct.tmul_mul_tmul, DualNumber.eps_mul_eps, TensorProduct.tmul_zero]
    · intro a; exact Commute.all (S := K ⊗[F2] A) _ _⟩

noncomputable def u (t : K) : K ⊗[F2] A →ₐ[K] K ⊗[F2] A :=
  Algebra.TensorProduct.lift (Algebra.ofId K _) (g t) (fun _ _ => Commute.all (S := K ⊗[F2] A) _ _)

lemma g_eps (t : K) : g t DualNumber.eps = t ⊗ₜ DualNumber.eps :=
  DualNumber.lift_apply_eps _

lemma u_eps (t : K) : u t (1 ⊗ₜ DualNumber.eps) = t ⊗ₜ DualNumber.eps := by
  rw [u, Algebra.TensorProduct.lift_tmul, g_eps]
  simp

lemma u_comp (t r : K) (ht : t * r = 1) : (u t).comp (u r) = AlgHom.id K _ := by
  apply Algebra.TensorProduct.ext
  · exact Subsingleton.elim _ _
  · apply DualNumber.algHom_ext
    simp only [AlgHom.coe_comp, AlgHom.coe_restrictScalars', Function.comp_apply,
      Algebra.TensorProduct.includeRight_apply, AlgHom.id_apply]
    rw [u_eps]
    have : r ⊗ₜ[F2] (DualNumber.eps : A) = r • ((1 : K) ⊗ₜ DualNumber.eps) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [this, map_smul, u_eps, TensorProduct.smul_tmul', smul_eq_mul, mul_comm, ht]

end OMA.Cool8_334839

open OMA.Cool8_334839 in
theorem OMA.solution : type_of% @OMA.S_mo_334839.main := by
  intro H
  obtain ⟨t, ht0, ht1⟩ : ∃ t : K, t ≠ 0 ∧ t ≠ 1 := by
    by_contra hc
    push Not at hc
    have hsub : (Set.univ : Set K) ⊆ {0, 1} := fun x _ => by
      by_cases hx : x = 0
      · simp [hx]
      · simp [hc x hx]
    have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_univ, GaloisField.card 2 2 (by norm_num)] at h1
    have h2 : ({0, 1} : Set K).ncard ≤ 2 := Set.ncard_insert_le _ _ |>.trans (by simp)
    omega
  let ψ : K ⊗[F2] A ≃ₐ[K] K ⊗[F2] A :=
    AlgEquiv.ofAlgHom (u t) (u t⁻¹) (u_comp t t⁻¹ (mul_inv_cancel₀ ht0))
      (u_comp t⁻¹ t (inv_mul_cancel₀ ht0))
  have := H F2 A s left_nd (fun y hy => left_nd y (fun x => by rw [mul_comm]; exact hy x))
    inv_s K ψ
  have h := LinearMap.congr_fun this ((1 : K) ⊗ₜ DualNumber.eps)
  simp only [LinearMap.coe_comp, Function.comp_apply, AlgEquiv.toLinearMap_apply] at h
  change (s.baseChange K) (u t (1 ⊗ₜ DualNumber.eps)) = _ at h
  rw [u_eps, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul] at h
  have h2 := congrArg (TensorProduct.rid F2 K) h
  simp [s_apply] at h2
  exact ht1 h2
