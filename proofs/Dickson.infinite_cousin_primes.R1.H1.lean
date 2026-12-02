import OMAReductions.R_Dickson_infinite_cousin_primes_R1
import Mathlib

/-! Each `k` gives the cousin pair `6k+1, 6k+5 = (6k+1)+4`; unboundedly many `k` give an
unbounded, hence infinite, set of such `p`. -/

theorem OMA.solution : OMA.R_Dickson_infinite_cousin_primes_R1.H1 := by
  intro h
  rw [Set.infinite_coe_iff]
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨k, hk, _, hp, hq⟩ := h a
  refine ⟨6 * k + 1, ⟨Nat.prime_iff.mp hp, ?_⟩, by omega⟩
  have e : 6 * k + 1 + 4 = 6 * k + 5 := by ring
  rw [e]
  exact Nat.prime_iff.mp hq
