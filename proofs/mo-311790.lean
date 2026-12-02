import OMAStatements.S_mo_311790
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_311790.main := by
  intro n hn
  haveI : NeZero n := ⟨by omega⟩
  haveI : Fact (1 < n) := ⟨hn⟩
  constructor
  · intro hp k hk v hv i
    haveI : Fact n.Prime := ⟨hp⟩
    have hstep : ∀ m : ℕ, ∀ j : ZMod n, v (j + (m : ZMod n) * k) = v j := by
      intro m
      induction m with
      | zero => intro j; simp
      | succ m ih =>
        intro j
        rw [show j + ((m + 1 : ℕ) : ZMod n) * k = (j + (m : ZMod n) * k) + k by push_cast; ring,
          hv, ih]
    have := hstep (i * k⁻¹).val 0
    rw [ZMod.natCast_zmod_val, zero_add, mul_assoc, inv_mul_cancel₀ hk, mul_one] at this
    exact this
  · intro h
    by_contra hnp
    set a := n.minFac with ha
    have ha1 : 1 < a := (Nat.minFac_prime (by omega)).one_lt
    have han : a < n := (Nat.not_prime_iff_minFac_lt (by omega)).1 hnp
    have hadvd : a ∣ n := Nat.minFac_dvd n
    have hk : (a : ZMod n) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
    let v : ZMod n → ℝ := fun i => if a ∣ i.val then 1 else 0
    have hv : ∀ i, v (i + (a : ZMod n)) = v i := by
      intro i
      simp only [v]
      rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt han]
      simp only [Nat.dvd_mod_iff hadvd, Nat.dvd_add_self_right]
    have h1 := h (a : ZMod n) hk v hv 1
    simp only [v, ZMod.val_one, ZMod.val_zero, dvd_zero, if_true] at h1
    rw [if_neg (Nat.not_dvd_of_pos_of_lt one_pos ha1)] at h1
    norm_num at h1
