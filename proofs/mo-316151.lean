import OMAStatements.S_mo_316151

theorem OMA.solution : type_of% @OMA.S_mo_316151.main := by
  intro k hk
  have hn : 2 ^ k - 1 ≠ 0 := by
    have : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega
  have hsub : {p : ℕ | p.Prime ∧ orderOf (2 : ZMod p) = k} ⊆
      ((2 ^ k - 1).primeFactors : Set ℕ) := by
    rintro p ⟨hp, ho⟩
    haveI := Fact.mk hp
    have h1 : (2 : ZMod p) ^ k = 1 := ho ▸ pow_orderOf_eq_one _
    have h2 : (((2 ^ k - 1 : ℕ) : ℤ) : ZMod p) = 0 := by
      rw [Nat.cast_sub (Nat.one_le_two_pow)]
      push_cast
      rw [h1, sub_self]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h2
    have h3 : p ∣ 2 ^ k - 1 := by exact_mod_cast h2
    simp only [Finset.mem_coe, Nat.mem_primeFactors]
    exact ⟨hp, h3, hn⟩
  calc {p : ℕ | p.Prime ∧ orderOf (2 : ZMod p) = k}.ncard
      ≤ ((2 ^ k - 1).primeFactors : Set ℕ).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (2 ^ k - 1).primeFactors.card := Set.ncard_coe_finset _
    _ ≤ k := by
      have h4 : 2 ^ (2 ^ k - 1).primeFactors.card ≤ ∏ p ∈ (2 ^ k - 1).primeFactors, p :=
        Finset.pow_card_le_prod _ _ _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
      have h5 : ∏ p ∈ (2 ^ k - 1).primeFactors, p ≤ 2 ^ k - 1 :=
        Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd _)
      have h6 : 2 ^ (2 ^ k - 1).primeFactors.card < 2 ^ k := by
        have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        omega
      exact le_of_lt ((Nat.pow_lt_pow_iff_right (by norm_num)).mp h6)
