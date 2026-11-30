import OMAStatements.S_mo_146572

theorem OMA.solution : type_of% @OMA.S_mo_146572.main := by
  intro n a hn ha
  rcases Nat.lt_or_ge a 2 with h | h
  · have : a = 1 := by omega
    subst this
    simp
  have hbig : 2 ≤ a ^ n := le_trans h (Nat.le_self_pow hn.ne' a)
  set m := a ^ n - 1 with hm
  haveI : NeZero m := ⟨by omega⟩
  have hpow : ((a : ZMod m)) ^ n = 1 := by
    have e : ((a ^ n : ℕ) : ZMod m) = ((m + 1 : ℕ) : ZMod m) := by
      congr 1; omega
    push_cast at e
    rw [e, ZMod.natCast_self, zero_add]
  let u := (IsUnit.of_pow_eq_one hpow hn.ne').unit
  have hu : (u : ZMod m) = a := rfl
  have hord : orderOf u = n := by
    rw [orderOf_eq_iff hn]
    refine ⟨Units.ext (by push_cast [hu]; exact hpow), fun k hk hk0 huk => ?_⟩
    have h1 : ((a : ZMod m)) ^ k = 1 := by
      have := congrArg (fun v : (ZMod m)ˣ => (v : ZMod m)) huk
      simpa [hu] using this
    have hak : 1 ≤ a ^ k := Nat.one_le_pow _ _ (by omega)
    have h2 : (((a ^ k - 1 : ℕ)) : ZMod m) = 0 := by
      rw [Nat.cast_sub hak]; push_cast; rw [h1, sub_self]
    rw [ZMod.natCast_eq_zero_iff] at h2
    have hlt : a ^ k < a ^ n := Nat.pow_lt_pow_right (by omega) hk
    have hpos : 0 < a ^ k - 1 := by
      have : 2 ≤ a ^ k := le_trans h (Nat.le_self_pow hk0.ne' a)
      omega
    have := Nat.le_of_dvd hpos h2
    omega
  rw [← hord, ← ZMod.card_units_eq_totient]
  exact orderOf_dvd_card
