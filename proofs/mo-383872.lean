import OMAStatements.S_mo_383872

-- Credit: @faddat

theorem OMA.egz_C1 (n : ℕ) (k : ℕ → ℕ) (hmono : ∀ i j, i ≤ j → j < n → k i ≤ k j)
    (S1 : ∀ m : ℕ, m ≤ ∑ i ∈ Finset.range n, k i →
        ∃ T ⊆ Finset.range n, ∑ i ∈ T, k i = m) :
    ∀ j < n, k j ≤ 1 + ∑ i ∈ Finset.range j, k i := by
  intro j hj
  by_contra hlt
  have hK : k j ≤ ∑ i ∈ Finset.range n, k i :=
    Finset.single_le_sum (f := k) (fun i _ => Nat.zero_le _) (Finset.mem_range.2 hj)
  obtain ⟨T, hT, hTs⟩ := S1 (∑ i ∈ Finset.range j, k i + 1) (by omega)
  have hsub : T ⊆ Finset.range j := by
    intro i hi
    rw [Finset.mem_range]
    by_contra hji
    have h1 : k j ≤ k i := hmono j i (by omega) (Finset.mem_range.1 (hT hi))
    have h2 : k i ≤ ∑ i ∈ T, k i :=
      Finset.single_le_sum (f := k) (fun i _ => Nat.zero_le _) hi
    omega
  have := Finset.sum_le_sum_of_subset (f := k) hsub
  omega

theorem OMA.egz_fwd (n : ℕ) : ∀ (k : ℕ → ℕ), (∀ i < n, 0 < k i) →
    (∀ j < n, k j ≤ 1 + ∑ i ∈ Finset.range j, k i) →
    ∀ A : Finset ℤ, A.card = ∑ i ∈ Finset.range n, k i →
      ∃ f : ℤ → ℕ, (∀ x ∈ A, f x < n) ∧ ∀ i < n,
        (A.filter (fun x => f x = i)).card = k i ∧
        ((k i : ℕ) : ℤ) ∣ ∑ x ∈ A.filter (fun x => f x = i), x := by
  induction n with
  | zero =>
    intro k _ _ A hA
    have hA0 : A = ∅ := Finset.card_eq_zero.1 (by simpa using hA)
    subst hA0
    exact ⟨fun _ => 0, by simp, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ n ih =>
    intro k hpos hcond A hA
    rw [Finset.sum_range_succ] at hA
    have h2 := hcond n (Nat.lt_succ_self n)
    obtain ⟨B, hBA, hBc, hBd⟩ := Int.erdos_ginzburg_ziv (s := A) (n := k n)
      (fun x : ℤ => x) (by omega)
    obtain ⟨f', hf'1, hf'2⟩ := ih k (fun i hi => hpos i (by omega))
      (fun j hj => hcond j (by omega)) (A \ B)
      (by rw [Finset.card_sdiff_of_subset hBA]; omega)
    refine ⟨fun x => if x ∈ B then n else f' x, ?_, ?_⟩
    · intro x hx
      by_cases hxB : x ∈ B
      · simp [hxB]
      · simp only [hxB, if_false]
        have := hf'1 x (Finset.mem_sdiff.2 ⟨hx, hxB⟩)
        omega
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | hin
      · have e : A.filter (fun x => (if x ∈ B then n else f' x) = i)
            = (A \ B).filter (fun x => f' x = i) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_sdiff]
          by_cases hxB : x ∈ B
          · simp only [hxB, if_true, not_true_eq_false, and_false, false_and, iff_false, not_and]
            intro _
            omega
          · simp [hxB]
        rw [e]
        exact hf'2 i hlt
      · rw [hin]
        have e : A.filter (fun x => (if x ∈ B then n else f' x) = n) = B := by
          ext x
          simp only [Finset.mem_filter]
          by_cases hxB : x ∈ B
          · simp [hxB, hBA hxB]
          · simp only [hxB, if_false]
            constructor
            · rintro ⟨hx, hfx⟩
              have := hf'1 x (Finset.mem_sdiff.2 ⟨hx, hxB⟩)
              omega
            · intro h
              exact h.elim
        rw [e]
        exact ⟨hBc, hBd⟩

theorem OMA.egz_bwd (n : ℕ) (k : ℕ → ℕ) (hpos : ∀ i < n, 0 < k i)
    (S2 : ∀ A : Finset ℤ, A.card = ∑ i ∈ Finset.range n, k i →
        ∃ f : ℤ → ℕ, (∀ x ∈ A, f x < n) ∧ ∀ i < n,
          (A.filter (fun x => f x = i)).card = k i ∧
          ((k i : ℕ) : ℤ) ∣ ∑ x ∈ A.filter (fun x => f x = i), x) :
    ∀ m : ℕ, m ≤ ∑ i ∈ Finset.range n, k i →
        ∃ T ⊆ Finset.range n, ∑ i ∈ T, k i = m := by
  classical
  intro m hm
  obtain ⟨L, hL⟩ : ∃ L : ℕ, L = ∏ i ∈ Finset.range n, k i := ⟨_, rfl⟩
  have hLpos : 0 < L := by
    rw [hL]
    exact Finset.prod_pos (fun i hi => hpos i (Finset.mem_range.1 hi))
  have hLz : (L : ℤ) ≠ 0 := by exact_mod_cast hLpos.ne'
  have hdvd : ∀ i < n, ((k i : ℕ) : ℤ) ∣ (L : ℤ) := by
    intro i hi
    rw [hL]
    exact_mod_cast Finset.dvd_prod_of_mem k (Finset.mem_range.2 hi)
  obtain ⟨Ones, hOnes⟩ : ∃ O : Finset ℤ,
      O = (Finset.range m).image (fun j : ℕ => (L : ℤ) * j + 1) := ⟨_, rfl⟩
  obtain ⟨Zeros, hZeros⟩ : ∃ Z : Finset ℤ,
      Z = (Finset.range (∑ i ∈ Finset.range n, k i - m)).image
        (fun j : ℕ => -((L : ℤ) * j)) := ⟨_, rfl⟩
  have hOc : Ones.card = m := by
    rw [hOnes, Finset.card_image_of_injective, Finset.card_range]
    intro a b h
    have h' : (L : ℤ) * a = L * b := by
      have h1 : (L : ℤ) * a + 1 = L * b + 1 := h
      linarith
    exact_mod_cast mul_left_cancel₀ hLz h'
  have hZc : Zeros.card = ∑ i ∈ Finset.range n, k i - m := by
    rw [hZeros, Finset.card_image_of_injective, Finset.card_range]
    intro a b h
    have h' : (L : ℤ) * a = L * b := by
      have h1 : -((L : ℤ) * a) = -(L * b) := h
      linarith
    exact_mod_cast mul_left_cancel₀ hLz h'
  have hdisj : Disjoint Ones Zeros := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    rw [hOnes] at hx
    rw [hZeros] at hx'
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨b, -, hb⟩ := Finset.mem_image.1 hx'
    have h1 : (0 : ℤ) ≤ (L : ℤ) * a := by positivity
    have h2 : (0 : ℤ) ≤ (L : ℤ) * b := by positivity
    linarith
  obtain ⟨f, hf1, hf2⟩ := S2 (Ones ∪ Zeros)
    (by rw [Finset.card_union_of_disjoint hdisj, hOc, hZc]; omega)
  have hc : ∀ i < n, (Ones.filter (fun x => f x = i)).card = 0 ∨
      (Ones.filter (fun x => f x = i)).card = k i := by
    intro i hi
    obtain ⟨h1, h2⟩ := hf2 i hi
    have hle : (Ones.filter (fun x => f x = i)).card ≤ k i := by
      rw [← h1]
      apply Finset.card_le_card
      apply Finset.filter_subset_filter
      exact Finset.subset_union_left
    have hd : k i ∣ (Ones.filter (fun x => f x = i)).card := by
      rw [Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter hdisj)] at h2
      have hz : ((k i : ℕ) : ℤ) ∣ ∑ x ∈ Zeros.filter (fun x => f x = i), x := by
        apply Finset.dvd_sum
        intro x hx
        have hxZ := (Finset.mem_filter.1 hx).1
        rw [hZeros] at hxZ
        obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hxZ
        exact (dvd_neg).2 (Dvd.dvd.mul_right (hdvd i hi) _)
      have ho : ((k i : ℕ) : ℤ) ∣ ∑ x ∈ Ones.filter (fun x => f x = i), (x - 1) := by
        apply Finset.dvd_sum
        intro x hx
        have hxO := (Finset.mem_filter.1 hx).1
        rw [hOnes] at hxO
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hxO
        rw [add_sub_cancel_right]
        exact Dvd.dvd.mul_right (hdvd i hi) _
      have hs : ∑ x ∈ Ones.filter (fun x => f x = i), x
          = ∑ x ∈ Ones.filter (fun x => f x = i), (x - 1)
            + ((Ones.filter (fun x => f x = i)).card : ℤ) := by
        rw [Finset.sum_sub_distrib]
        simp
      have h3 : ((k i : ℕ) : ℤ) ∣ ∑ x ∈ Ones.filter (fun x => f x = i), x :=
        (dvd_add_left hz).1 h2
      rw [hs] at h3
      have h4 : ((k i : ℕ) : ℤ) ∣ ((Ones.filter (fun x => f x = i)).card : ℤ) :=
        (dvd_add_right ho).1 h3
      exact_mod_cast h4
    by_cases h0 : (Ones.filter (fun x => f x = i)).card = 0
    · exact Or.inl h0
    · exact Or.inr (le_antisymm hle (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hd))
  have hsum : ∑ i ∈ Finset.range n, (Ones.filter (fun x => f x = i)).card = m := by
    rw [← hOc]
    symm
    apply Finset.card_eq_sum_card_fiberwise
    intro x hx
    exact Finset.mem_coe.2 (Finset.mem_range.2 (hf1 x (Finset.mem_union_left _ (Finset.mem_coe.1 hx))))
  refine ⟨(Finset.range n).filter (fun i => (Ones.filter (fun x => f x = i)).card = k i),
    Finset.filter_subset _ _, ?_⟩
  rw [← hsum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  split_ifs with hki
  · exact hki.symm
  · rcases hc i (Finset.mem_range.1 hi) with h | h
    · exact h.symm
    · exact absurd h hki

theorem OMA.solution : type_of% @OMA.S_mo_383872.main := by
  intro n k hpos hmono
  constructor
  · intro S1
    exact OMA.egz_fwd n k hpos (OMA.egz_C1 n k hmono S1)
  · intro S2
    exact OMA.egz_bwd n k hpos S2
