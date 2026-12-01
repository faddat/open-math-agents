import OMAReductions.R_mo_360496_R1
import Mathlib

theorem OMA.solution : OMA.R_mo_360496_R1.H1 := by
  intro n hn hsq
  have hdiv : n ∣ OMA.S_mo_360496.P (n - 1) := by
    refine (hsq.dvd_primorial).trans ?_
    unfold primorial OMA.S_mo_360496.P
    rw [← Finset.prod_image (f := fun p => p)
      (fun x _ y _ h => Nat.nth_injective Nat.infinite_setOf_prime h)]
    apply Finset.prod_dvd_prod_of_subset
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    rw [Finset.mem_image]
    refine ⟨Nat.count Nat.Prime p, ?_, Nat.nth_count hp.2⟩
    have := Nat.add_two_le_nth_prime (Nat.count Nat.Prime p)
    rw [Nat.nth_count hp.2] at this
    rw [Finset.mem_range]
    omega
  have hPn : n ∣ OMA.S_mo_360496.P n := by
    refine hdiv.trans ?_
    unfold OMA.S_mo_360496.P
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_subset_range.mpr (Nat.sub_le n 1))
  have h1 : (n : ℤ) ∣ (OMA.S_mo_360496.P (n - 1) : ℤ) := Int.natCast_dvd_natCast.mpr hdiv
  have h2 : (n : ℤ) ∣ (OMA.S_mo_360496.P n : ℤ) := Int.natCast_dvd_natCast.mpr hPn
  refine ⟨n - 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, n - 1,
    Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, ?_, ?_⟩
  · exact Int.modEq_iff_dvd.mpr (dvd_sub h1 h2)
  · apply Int.modEq_iff_dvd.mpr
    rw [show -(OMA.S_mo_360496.P (n - 1) : ℤ) - (OMA.S_mo_360496.P n : ℤ)
        = -((OMA.S_mo_360496.P (n - 1) : ℤ) + (OMA.S_mo_360496.P n : ℤ)) by ring]
    exact dvd_neg.mpr (dvd_add h1 h2)
