import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R1_H2_R2
import Mathlib

/-! Fewer than `k` prime factors `p` of `m` satisfy `p ^ k > m`: if `S` were `k` or more of them,
then `(∏_{p ∈ S} p) ^ k = ∏_{p ∈ S} p ^ k > m ^ |S| ≥ m ^ k`, while `∏_{p ∈ S} p` divides `m`. -/

namespace OMA.Erdos1052R4H1R1H2R1H2R2H1

theorem count_lt (m k : ℕ) (hm : 0 < m) (hk : 0 < k) :
    (m.primeFactors.filter (fun p => m < p ^ k)).card < k := by
  set S := m.primeFactors.filter (fun p => m < p ^ k) with hS
  by_contra hc
  push_neg at hc
  have hsub : S ⊆ m.primeFactors := Finset.filter_subset _ _
  have hdvd : (∏ p ∈ S, p) ∣ m :=
    (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd m)
  have hle : ∏ p ∈ S, p ≤ m := Nat.le_of_dvd hm hdvd
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hlt : ∏ _p ∈ S, m < ∏ p ∈ S, p ^ k :=
    Finset.prod_lt_prod_of_nonempty (fun _ _ => hm) (fun p hp => (Finset.mem_filter.mp hp).2) hne
  rw [Finset.prod_const, Finset.prod_pow] at hlt
  have h1 : m ^ k ≤ m ^ S.card := Nat.pow_le_pow_right hm hc
  have h2 : (∏ p ∈ S, p) ^ k ≤ m ^ k := Nat.pow_le_pow_left hle k
  omega

end OMA.Erdos1052R4H1R1H2R1H2R2H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R1_H2_R2.H1 := by
  intro m k hm hk
  exact OMA.Erdos1052R4H1R1H2R1H2R2H1.count_lt m k hm hk
