import OMAStatements.S_mo_269516
import Mathlib

open Polynomial OMA.S_mo_269516 in
theorem OMA.solution : type_of% @OMA.S_mo_269516.main := by
  have hroot : (AdjoinRoot.root P) ^ 2 = AdjoinRoot.of P (X ^ 4 + X) := by
    have := AdjoinRoot.eval₂_root P
    simp only [P, eval₂_sub, eval₂_X_pow, eval₂_C] at this
    exact sub_eq_zero.mp this
  have hPz : eval₂ (evalRingHom (0 : ℂ)) (0 : ℂ) P = 0 := by
    show eval₂ (evalRingHom (0 : ℂ)) (0 : ℂ) (X ^ 2 - C (X ^ 4 + X)) = 0
    rw [eval₂_sub, eval₂_X_pow, eval₂_C]
    simp
  set ψ := AdjoinRoot.lift (evalRingHom (0 : ℂ)) (0 : ℂ) hPz with hψ
  have hsurj : Function.Surjective ψ := by
    intro c
    refine ⟨AdjoinRoot.of P (C c), ?_⟩
    rw [hψ, AdjoinRoot.lift_of]
    simp
  have hker : RingHom.ker ψ = Ideal.span {AdjoinRoot.of P X, AdjoinRoot.root P} := by
    apply le_antisymm
    · intro f hf
      obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective f
      rw [RingHom.mem_ker, hψ, AdjoinRoot.lift_mk, eval₂_at_zero] at hf
      have hX : X ∣ g.coeff 0 := by
        rw [X_dvd_iff, coeff_zero_eq_eval_zero]
        simpa using hf
      obtain ⟨r, hr⟩ := hX
      have hg : g = C (g.coeff 0) + X * g.divX := by
        rw [add_comm]; exact (X_mul_divX_add g).symm
      rw [hg, map_add, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_C, hr, map_mul]
      refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
    · rw [Ideal.span_le]
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · rw [SetLike.mem_coe, RingHom.mem_ker, hψ, AdjoinRoot.lift_of]; simp
      · rw [SetLike.mem_coe, RingHom.mem_ker, hψ, AdjoinRoot.lift_root]
  have hspan : Ideal.span {AdjoinRoot.root P - AdjoinRoot.of P (X ^ 2)} =
      Ideal.span {AdjoinRoot.of P X, AdjoinRoot.root P} := by
    have hx : AdjoinRoot.of P X = (AdjoinRoot.root P - AdjoinRoot.of P (X ^ 2)) *
        (AdjoinRoot.root P + AdjoinRoot.of P (X ^ 2)) := by
      have : (AdjoinRoot.root P - AdjoinRoot.of P (X ^ 2)) *
          (AdjoinRoot.root P + AdjoinRoot.of P (X ^ 2)) =
          (AdjoinRoot.root P) ^ 2 - AdjoinRoot.of P (X ^ 2) ^ 2 := by ring
      rw [this, hroot, ← map_pow, ← map_sub]
      congr 1; ring
    apply le_antisymm
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
      rw [map_pow]
      exact Ideal.sub_mem _ (Ideal.subset_span (by simp))
        (Ideal.pow_mem_of_mem _ (Ideal.subset_span (by simp)) 2 (by norm_num))
    · have hxm : AdjoinRoot.of P X ∈
          Ideal.span {AdjoinRoot.root P - AdjoinRoot.of P (X ^ 2)} := by
        rw [hx]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
      rw [Ideal.span_le]
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact hxm
      · have : AdjoinRoot.root P = (AdjoinRoot.root P - AdjoinRoot.of P (X ^ 2)) +
            AdjoinRoot.of P X * AdjoinRoot.of P X := by
          rw [map_pow]; ring
        have hmem : (AdjoinRoot.root P - AdjoinRoot.of P (X ^ 2)) +
            AdjoinRoot.of P X * AdjoinRoot.of P X ∈
            Ideal.span {AdjoinRoot.root P - AdjoinRoot.of P (X ^ 2)} :=
          Ideal.add_mem _ (Ideal.subset_span (by simp)) (Ideal.mul_mem_right _ _ hxm)
        rw [← this] at hmem
        exact hmem
  have hne : AdjoinRoot.root P - AdjoinRoot.of P (X ^ 2) ≠ 0 := by
    intro h0
    have h1 : AdjoinRoot.mk P (X - C (X ^ 2)) = 0 := by
      rw [map_sub, AdjoinRoot.mk_X, AdjoinRoot.mk_C]; exact h0
    rw [AdjoinRoot.mk_eq_zero] at h1
    have hd := natDegree_le_of_dvd h1 (X_sub_C_ne_zero _)
    rw [natDegree_X_sub_C] at hd
    have : P.natDegree = 2 := by
      show (X ^ 2 - C (X ^ 4 + X) : (ℂ[X])[X]).natDegree = 2
      exact natDegree_X_pow_sub_C
    omega
  refine ⟨?_, hspan⟩
  rw [← Ideal.span_singleton_prime hne, hspan, ← hker]
  exact (RingHom.ker_isMaximal_of_surjective ψ hsurj).isPrime
