import OMAStatements.S_mo_316313
import Mathlib

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_mo_316313.main := by
  intro K _ row
  constructor
  · rintro ⟨P, Q, hQ0, h⟩
    refine ⟨Q.natDegree, max (P.natDegree + 1) Q.natDegree,
      fun i => -(Q.coeff (i + 1)) / Q.coeff 0, le_max_right _ _, ?_⟩
    intro n hn
    have hc := congrArg (PowerSeries.coeff n) h
    rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
      PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => PowerSeries.coeff a (Q : PowerSeries (RatFunc K)) *
          PowerSeries.coeff b (OMA.S_mo_316313.series row))] at hc
    simp only [Polynomial.coeff_coe, OMA.S_mo_316313.series, PowerSeries.coeff_mk] at hc
    have hsub : ∑ x ∈ Finset.range (Q.natDegree + 1), Q.coeff x * row (n - x) =
        ∑ x ∈ Finset.range n.succ, Q.coeff x * row (n - x) :=
      Finset.sum_subset (Finset.range_subset_range.2 (by omega)) (fun k _ hk' => by
        rw [Finset.mem_range] at hk'
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul])
    rw [← hsub, Finset.sum_range_succ'] at hc
    simp only [Nat.sub_zero] at hc
    have hrow : row n = -(∑ i ∈ Finset.range Q.natDegree, Q.coeff (i + 1) * row (n - (i + 1))) /
        Q.coeff 0 := by
      field_simp
      linear_combination hc
    rw [hrow, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · rintro ⟨d, N, c, hd, hrec⟩
    refine ⟨PowerSeries.trunc N ((((1 : Polynomial (RatFunc K)) -
        ∑ i ∈ Finset.range d, Polynomial.C (c i) * Polynomial.X ^ (i + 1)) : Polynomial (RatFunc K)) *
          OMA.S_mo_316313.series row),
      1 - ∑ i ∈ Finset.range d, Polynomial.C (c i) * Polynomial.X ^ (i + 1), ?_, ?_⟩
    · simp [Polynomial.coeff_one, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow]
    · ext n
      rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
      split_ifs with hn
      · rfl
      · push Not at hn
        have e : (((1 : Polynomial (RatFunc K)) -
            ∑ i ∈ Finset.range d, Polynomial.C (c i) * Polynomial.X ^ (i + 1) :
              Polynomial (RatFunc K)) : PowerSeries (RatFunc K)) =
            1 - ∑ i ∈ Finset.range d, PowerSeries.C (c i) * PowerSeries.X ^ (i + 1) := by
          rw [Polynomial.coe_sub, Polynomial.coe_one]
          congr 1
          rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [Polynomial.coeToPowerSeries.ringHom_apply]
          simp
        rw [e, sub_mul, Finset.sum_mul, map_sub, map_sum, one_mul]
        simp only [OMA.S_mo_316313.series, PowerSeries.coeff_mk]
        rw [hrec n (by omega), sub_eq_zero]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_range] at hi
        rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', if_pos (by omega),
          PowerSeries.coeff_mk]
