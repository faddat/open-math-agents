import OMAStatements.S_oeis_a131883

-- Credit: @faddat

open Nat in
theorem OMA.aux_bound : ∀ m : ℕ, (Odd m → m ≤ φ m ^ 2) ∧ m ≤ 2 * φ m ^ 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.lt_or_ge m 2 with hm | hm
    · interval_cases m <;> simp
    rcases Nat.even_or_odd m with he | ho
    · refine ⟨fun h => absurd he (Nat.not_even_iff_odd.mpr h), ?_⟩
      obtain ⟨q, hq⟩ := he
      have hq2 : m = 2 * q := by omega
      have hqlt : q < m := by omega
      have ihq := ih q hqlt
      rcases Nat.even_or_odd q with hqe | hqo
      · rw [hq2, Nat.totient_two_mul_of_even hqe]
        nlinarith [ihq.2]
      · rw [hq2, Nat.totient_two_mul_of_odd hqo]
        have := ihq.1 hqo
        omega
    · have key : m ≤ φ m ^ 2 := by
        have hp : (Nat.minFac m).Prime := Nat.minFac_prime (by omega)
        obtain ⟨q, hq⟩ := Nat.minFac_dvd m
        set p := Nat.minFac m with hpdef
        have hqpos : 0 < q := by
          rcases Nat.eq_zero_or_pos q with h | h
          · subst h; omega
          · exact h
        have hpodd : Odd p := by
          rcases hp.eq_two_or_odd' with h2 | h
          · exfalso
            rw [h2] at hq
            have : Even m := ⟨q, by omega⟩
            exact (Nat.not_even_iff_odd.mpr ho) this
          · exact h
        have hqodd : Odd q := by
          rcases Nat.even_or_odd q with h | h
          · exfalso
            have : Even m := by rw [hq]; exact h.mul_left p
            exact (Nat.not_even_iff_odd.mpr ho) this
          · exact h
        have hp3 : 3 ≤ p := by
          have := hp.two_le
          rcases hpodd with ⟨c, hc⟩
          omega
        have hqlt : q < m := by
          rw [hq]; nlinarith
        have ihq := (ih q hqlt).1 hqodd
        have h1 : φ p * φ q ≤ φ m := by
          rw [hq]; exact Nat.totient_super_multiplicative p q
        rw [Nat.totient_prime hp] at h1
        have h2 : p ≤ (p - 1) ^ 2 := by
          have hc : p - 1 + 1 = p := by omega
          have hc2 : 2 ≤ p - 1 := by omega
          nlinarith
        calc m = p * q := hq
          _ ≤ (p - 1) ^ 2 * φ q ^ 2 := Nat.mul_le_mul h2 ihq
          _ = ((p - 1) * φ q) ^ 2 := by ring
          _ ≤ φ m ^ 2 := Nat.pow_le_pow_left h1 2
      exact ⟨fun _ => key, by omega⟩

theorem OMA.aux_bdd (k : ℕ) : BddAbove {m : ℕ | Nat.totient m = k} := by
  refine ⟨2 * k ^ 2, ?_⟩
  intro m hm
  have := (OMA.aux_bound m).2
  have hm' : Nat.totient m = k := hm
  rw [hm'] at this
  exact this

theorem OMA.aux_spec (n : ℕ) (hn : 1 ≤ n) :
    (∃ k : ℕ, n + 1 ≤ k ∧ k ≤ 2 * n ∧ Nat.totient k = OMA.S_oeis_a131883.a n) ∧
    (∀ k : ℕ, n + 1 ≤ k → k ≤ 2 * n → OMA.S_oeis_a131883.a n ≤ Nat.totient k) := by
  have hne : {v : ℕ | ∃ k : ℕ, n + 1 ≤ k ∧ k ≤ 2 * n ∧ Nat.totient k = v}.Nonempty :=
    ⟨Nat.totient (n + 1), n + 1, le_rfl, by omega, rfl⟩
  refine ⟨Nat.sInf_mem hne, ?_⟩
  intro k h1 h2
  exact Nat.sInf_le ⟨k, h1, h2, rfl⟩

theorem OMA.aux_key (n : ℕ) (hn : 1 ≤ n) :
    ∀ j : ℕ, n < j → OMA.S_oeis_a131883.a n ≤ Nat.totient j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    rcases Nat.lt_or_ge (2 * n) j with hbig | hsmall
    swap
    · exact (OMA.aux_spec n hn).2 j hj hsmall
    rcases Nat.even_or_odd j with he | ho
    · obtain ⟨q, hq⟩ := he
      have hq2 : j = 2 * q := by omega
      have h1 := ih q (by omega) (by omega)
      have h2 : Nat.totient q ≤ Nat.totient j := by
        rw [hq2]
        rcases Nat.even_or_odd q with hqe | hqo
        · rw [Nat.totient_two_mul_of_even hqe]; omega
        · rw [Nat.totient_two_mul_of_odd hqo]
      exact h1.trans h2
    · have hp : (Nat.minFac j).Prime := Nat.minFac_prime (by omega)
      obtain ⟨q, hq⟩ := Nat.minFac_dvd j
      set p := Nat.minFac j with hpdef
      have hqpos : 0 < q := by
        rcases Nat.eq_zero_or_pos q with h | h
        · subst h; omega
        · exact h
      have hpodd : Odd p := by
        rcases hp.eq_two_or_odd' with h2 | h
        · exfalso
          rw [h2] at hq
          have : Even j := ⟨q, by omega⟩
          exact (Nat.not_even_iff_odd.mpr ho) this
        · exact h
      have hqodd : Odd q := by
        rcases Nat.even_or_odd q with h | h
        · exfalso
          have : Even j := by rw [hq]; exact h.mul_left p
          exact (Nat.not_even_iff_odd.mpr ho) this
        · exact h
      have hp3 : 3 ≤ p := by
        have := hp.two_le
        rcases hpodd with ⟨c, hc⟩
        omega
      -- the power of two just below p
      set e := Nat.log 2 p with hedef
      have he1 : 2 ^ e ≤ p := Nat.pow_log_le_self 2 (by omega)
      have he2 : p < 2 ^ (e + 1) := Nat.lt_pow_succ_log_self (by norm_num) p
      have he0 : 1 ≤ e := by
        rcases Nat.eq_zero_or_pos e with h | h
        · rw [h] at he2; norm_num at he2; omega
        · exact h
      have hne : 2 ^ e ≠ p := by
        intro h
        have : Even p := by
          rw [← h]
          exact (Nat.even_pow.mpr ⟨even_two, by omega⟩)
        exact (Nat.not_even_iff_odd.mpr hpodd) this
      have he3 : 2 ^ e ≤ p - 1 := by omega
      have hklt : 2 ^ e * q < j := by
        rw [hq]
        exact Nat.mul_lt_mul_of_pos_right (by omega) hqpos
      have hkgt : n < 2 ^ e * q := by
        have h3 : p * q < 2 ^ (e + 1) * q := Nat.mul_lt_mul_of_pos_right he2 hqpos
        rw [pow_succ] at h3
        nlinarith
      have h1 := ih (2 ^ e * q) hklt hkgt
      have hcop : Nat.Coprime (2 ^ e) q :=
        Nat.Coprime.pow_left e (Nat.coprime_two_left.mpr hqodd)
      have h2 : Nat.totient (2 ^ e * q) ≤ Nat.totient j := by
        rw [Nat.totient_mul hcop]
        have h4 : Nat.totient p * Nat.totient q ≤ Nat.totient j := by
          rw [hq]; exact Nat.totient_super_multiplicative p q
        rw [Nat.totient_prime hp] at h4
        have h5 : Nat.totient (2 ^ e) ≤ p - 1 := (Nat.totient_le _).trans he3
        exact (Nat.mul_le_mul_right _ h5).trans h4
      exact h1.trans h2

theorem OMA.solution : type_of% @OMA.S_oeis_a131883.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨k, hk1, _, hk3⟩ := (OMA.aux_spec (n + 1) (by omega)).1
    rw [← hk3]
    exact OMA.aux_key n hn k (by omega)
  · ext v
    constructor
    · rintro ⟨n, hn, rfl⟩
      show 1 ≤ OMA.S_oeis_a131883.a n ∧ ∀ k : ℕ, 1 ≤ k → k < OMA.S_oeis_a131883.a n →
        OMA.S_oeis_a131883.M k < OMA.S_oeis_a131883.M (OMA.S_oeis_a131883.a n)
      obtain ⟨k, hk1, hk2, hk3⟩ := (OMA.aux_spec n hn).1
      have hvpos : 1 ≤ OMA.S_oeis_a131883.a n := by
        rw [← hk3]; exact Nat.totient_pos.mpr (by omega)
      have hmem : OMA.S_oeis_a131883.M (OMA.S_oeis_a131883.a n) ∈
          {m : ℕ | Nat.totient m = OMA.S_oeis_a131883.a n} :=
        Nat.sSup_mem ⟨k, hk3⟩ (OMA.aux_bdd _)
      have hkle : k ≤ OMA.S_oeis_a131883.M (OMA.S_oeis_a131883.a n) :=
        le_csSup (OMA.aux_bdd _) hk3
      refine ⟨hvpos, ?_⟩
      intro k' hk'1 hk'2
      by_contra hcon
      have hcon := Nat.le_of_not_lt hcon
      rcases Set.eq_empty_or_nonempty {m : ℕ | Nat.totient m = k'} with hemp | hnonemp
      · have : OMA.S_oeis_a131883.M k' = 0 := by
          unfold OMA.S_oeis_a131883.M
          rw [hemp]; simp
        omega
      · have hmem' : OMA.S_oeis_a131883.M k' ∈ {m : ℕ | Nat.totient m = k'} :=
          Nat.sSup_mem hnonemp (OMA.aux_bdd _)
        have := OMA.aux_key n hn (OMA.S_oeis_a131883.M k') (by omega)
        have hmem'' : Nat.totient (OMA.S_oeis_a131883.M k') = k' := hmem'
        omega
    · rintro ⟨hv, hrec⟩
      have hnonemp : {m : ℕ | Nat.totient m = v}.Nonempty := by
        rcases Set.eq_empty_or_nonempty {m : ℕ | Nat.totient m = v} with hemp | h
        · exfalso
          have hM0 : OMA.S_oeis_a131883.M v = 0 := by
            unfold OMA.S_oeis_a131883.M
            rw [hemp]; simp
          rcases Nat.eq_or_lt_of_le hv with h1 | h1
          · have : (1 : ℕ) ∈ {m : ℕ | Nat.totient m = v} := by
              show Nat.totient 1 = v
              rw [← h1]; rfl
            rw [hemp] at this
            exact this
          · have := hrec 1 le_rfl h1
            omega
        · exact h
      set m := OMA.S_oeis_a131883.M v with hmdef
      have hmem : Nat.totient m = v := Nat.sSup_mem hnonemp (OMA.aux_bdd _)
      have hsparse : ∀ j : ℕ, m < j → v < Nat.totient j := by
        intro j hj
        by_contra hcon
        have hcon := Nat.le_of_not_lt hcon
        rcases Nat.eq_or_lt_of_le hcon with heq | hlt
        · have : j ≤ m := le_csSup (OMA.aux_bdd _) heq
          omega
        · have hpos : 1 ≤ Nat.totient j := Nat.totient_pos.mpr (by omega)
          have h1 := hrec (Nat.totient j) hpos hlt
          have h2 : j ≤ OMA.S_oeis_a131883.M (Nat.totient j) :=
            le_csSup (OMA.aux_bdd _) rfl
          omega
      have hm0 : m ≠ 0 := by
        intro h; rw [h] at hmem; simp at hmem; omega
      have hm1 : m ≠ 1 := by
        intro h
        rw [h] at hmem
        have := hsparse 2 (by omega)
        rw [Nat.totient_two] at this
        simp at hmem
        omega
      show ∃ n : ℕ, 1 ≤ n ∧ OMA.S_oeis_a131883.a n = v
      refine ⟨m - 1, by omega, ?_⟩
      obtain ⟨k, hk1, hk2, hk3⟩ := (OMA.aux_spec (m - 1) (by omega)).1
      have hle := (OMA.aux_spec (m - 1) (by omega)).2 m (by omega) (by omega)
      rw [hmem] at hle
      apply le_antisymm hle
      rw [← hk3]
      rcases Nat.eq_or_lt_of_le (show m ≤ k by omega) with h | h
      · rw [← h, hmem]
      · exact (hsparse k h).le
