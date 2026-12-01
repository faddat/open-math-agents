import OMAStatements.S_oeis_a211175
import Mathlib

open OMA.S_oeis_a211175 in
theorem OMA.solution : type_of% @OMA.S_oeis_a211175.main := by
  intro hfin
  have hne : primeIndices.Nonempty := ⟨1, by norm_num [primeIndices]⟩
  have hbdd : BddAbove primeIndices := hfin.bddAbove
  have hg : IsGreatest primeIndices (sSup primeIndices) :=
    ⟨Nat.sSup_mem hne hbdd, fun x hx => le_csSup hbdd hx⟩
  refine ⟨sSup primeIndices, hg, ?_⟩
  set l := sSup primeIndices
  have notPrime : ∀ k, l < k → ¬ (k ^ 2 + 1).Prime := by
    intro k hk hp
    have := hg.2 (show k ∈ primeIndices from hp)
    omega
  ext p
  simp only [row, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hp, k, hlk, _, _, hdvd⟩
    by_cases h2 : p = 2
    · left; exact h2
    · right
      refine ⟨hp, ?_⟩
      have := Fact.mk hp
      have hsq : IsSquare (-1 : ZMod p) := by
        refine ⟨(k : ZMod p), ?_⟩
        have h0 : ((k ^ 2 + 1 : ℕ) : ZMod p) = 0 := by
          rw [ZMod.natCast_eq_zero_iff]; exact hdvd
        push_cast at h0
        linear_combination -h0
      have h3 := ZMod.exists_sq_eq_neg_one_iff.1 hsq
      have hodd := hp.eq_one_or_self_of_dvd 2
      have h2' : p % 2 = 1 := by
        rcases Nat.Prime.eq_two_or_odd hp with h | h
        · exact absurd h h2
        · exact h
      omega
  · rintro (rfl | ⟨hp, h1⟩)
    · refine ⟨Nat.prime_two, 2 * l + 1, by omega, WithTop.coe_lt_top _,
        notPrime _ (by omega), ⟨2 * l ^ 2 + 2 * l + 1, by ring⟩⟩
    · have := Fact.mk hp
      obtain ⟨y, hy⟩ := ZMod.exists_sq_eq_neg_one_iff.2 (by omega : p % 4 ≠ 3)
      have hp1 : 1 ≤ p := hp.one_lt.le
      refine ⟨hp, y.val + p * (l + 1), by nlinarith, WithTop.coe_lt_top _,
        notPrime _ (by nlinarith), ?_⟩
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      rw [ZMod.natCast_self, ZMod.natCast_zmod_val]
      linear_combination -hy
