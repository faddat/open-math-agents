import OMAStatements.S_mo_304199
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_304199.main := by
  intro R _ _ V p ℓ hp hcop hℓ
  haveI : Fact p.Prime := ⟨hp⟩
  have hℓ0 : ℓ ≠ 0 := by
    rintro rfl
    rw [Nat.coprime_zero_right] at hcop
    exact hp.one_lt.ne' hcop
  have hkill : ∀ q : R ⧸ V.toAddSubgroup, ℓ • q = 0 := by
    intro q
    induction q using QuotientAddGroup.induction_on with
    | H r =>
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
      show ℓ • r ∈ V
      rw [nsmul_eq_mul]
      exact V.mul_mem_right r hℓ
  haveI : Module.Finite ℤ (R ⧸ V.toAddSubgroup) :=
    Module.Finite.of_surjective (QuotientAddGroup.mk' V.toAddSubgroup).toIntLinearMap
      (QuotientAddGroup.mk'_surjective _)
  have htors : Module.IsTorsion ℤ (R ⧸ V.toAddSubgroup) := by
    intro q
    refine ⟨⟨(ℓ : ℤ), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hℓ0)⟩, ?_⟩
    show (ℓ : ℤ) • q = 0
    rw [natCast_zsmul]
    exact hkill q
  haveI : Finite (R ⧸ V.toAddSubgroup) := Module.finite_of_fg_torsion _ htors
  refine ⟨AddSubgroup.index_ne_zero_of_finite, ?_⟩
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
  intro hdvd
  obtain ⟨q, hq⟩ := exists_prime_addOrderOf_dvd_card' p hdvd
  have := addOrderOf_dvd_of_nsmul_eq_zero (hkill q)
  rw [hq] at this
  exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hcop this)
