import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R1_H2_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R4.H1.R1.H2.R1.H2.R2.H1
-- Proof: k distinct prime factors p of m with p^k > m would have product dividing m, so at most m, while the k-th
-- power of that product exceeds m^k.

namespace OMA.Step_Erdos1052_R4_R2_H1

theorem bigPrimeCount : ∀ m k : ℕ, 0 < m → 0 < k →
    (m.primeFactors.filter (fun p => m < p ^ k)).card < k := by
  intro m k hm hk
  by_contra hcon
  push Not at hcon
  obtain ⟨T, hTS, hTc⟩ := Finset.exists_subset_card_eq hcon
  have hTpf : T ⊆ m.primeFactors := hTS.trans (Finset.filter_subset _ _)
  have hdvd : ∏ p ∈ T, p ∣ m :=
    (Finset.prod_dvd_prod_of_subset _ _ id hTpf).trans (Nat.prod_primeFactors_dvd m)
  have hle : ∏ p ∈ T, p ≤ m := Nat.le_of_dvd hm hdvd
  have hTne : T.Nonempty := by rw [← Finset.card_pos, hTc]; exact hk
  have hlt : ∏ _p ∈ T, m < ∏ p ∈ T, p ^ k :=
    Finset.prod_lt_prod_of_nonempty (fun _ _ => hm) (fun p hp => (Finset.mem_filter.1 (hTS hp)).2) hTne
  rw [Finset.prod_const, hTc, Finset.prod_pow] at hlt
  have : (∏ p ∈ T, p) ^ k ≤ m ^ k := Nat.pow_le_pow_left hle k
  omega

end OMA.Step_Erdos1052_R4_R2_H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R1_H2_R2.H1 :=
  OMA.Step_Erdos1052_R4_R2_H1.bigPrimeCount
