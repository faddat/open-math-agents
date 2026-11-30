import OMAStatements.S_mo_108612

theorem OMA.solution : type_of% @OMA.S_mo_108612.main := by
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · apply Set.Finite.subset (Set.finite_singleton 0)
    intro x hx
    exact Nat.totient_eq_zero.mp hx
  apply Set.Finite.subset (Set.finite_Iic (n * ∏ p ∈ (Finset.range (n + 2)).filter Nat.Prime, p))
  intro x hx
  simp only [Set.mem_setOf_eq] at hx
  simp only [Set.mem_Iic]
  have hx0 : 0 < x := by
    rcases Nat.eq_zero_or_pos x with rfl | h
    · simp at hx; omega
    · exact h
  have hsub : x.primeFactors ⊆ (Finset.range (n + 2)).filter Nat.Prime := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    have h1 : p - 1 ∣ n := by
      rw [← Nat.totient_prime hpp, ← hx]; exact Nat.totient_dvd_of_dvd hdvd
    have h2 := Nat.le_of_dvd hn h1
    rw [Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, hpp⟩
  have hid := Nat.totient_mul_prod_primeFactors x
  rw [hx] at hid
  have hone : 1 ≤ ∏ p ∈ x.primeFactors, (p - 1) := by
    apply Finset.one_le_prod'
    intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  have hle : ∏ p ∈ x.primeFactors, p ≤ ∏ p ∈ (Finset.range (n + 2)).filter Nat.Prime, p := by
    apply Finset.prod_le_prod_of_subset_of_one_le' hsub
    intro p hp _
    exact (Finset.mem_filter.mp hp).2.one_lt.le
  calc x ≤ x * ∏ p ∈ x.primeFactors, (p - 1) := Nat.le_mul_of_pos_right x hone
    _ = n * ∏ p ∈ x.primeFactors, p := hid.symm
    _ ≤ n * ∏ p ∈ (Finset.range (n + 2)).filter Nat.Prime, p := Nat.mul_le_mul_left n hle
