import OMAStatements.S_mo_202788
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_202788.main := by
  intro F _ _ q hq
  have h2 : (2 : F) = 0 := by
    have h := FiniteField.cast_card_eq_zero F
    rw [hq] at h
    push_cast at h
    exact pow_eq_zero_iff (n := q) (by
      rintro rfl
      simp at hq
      exact absurd hq (Fintype.one_lt_card).ne') |>.1 h
  have hadd : ∀ x y : F, (x + y) ^ 4 + (x + y) ^ 2 + (x + y)
      = (x ^ 4 + x ^ 2 + x) + (y ^ 4 + y ^ 2 + y) := by
    intro x y
    linear_combination (2 * x ^ 3 * y + 3 * x ^ 2 * y ^ 2 + 2 * x * y ^ 3 + x * y) * h2
  refine ⟨hadd, fun h3q => ?_⟩
  rw [← Finite.injective_iff_bijective]
  have hker : ∀ z : F, z ^ 4 + z ^ 2 + z = 0 → z = 0 := by
    intro z h0
    by_contra hz
    have hc : z ^ 3 + z + 1 = 0 := by
      have : z * (z ^ 3 + z + 1) = 0 := by linear_combination h0
      exact (mul_eq_zero.1 this).resolve_left hz
    have h3 : z ^ 3 = z + 1 := by linear_combination hc - (z + 1) * h2
    have h4 : z ^ 4 = z ^ 2 + z := by linear_combination z * h3
    have h8 : z ^ 8 = z := by
      have e : z ^ 8 = (z ^ 4) ^ 2 := by ring
      rw [e, h4]
      linear_combination h4 + (z ^ 3 + z ^ 2) * h2
    have hpc : z ^ (2 ^ q) = z := by
      have := FiniteField.pow_card z
      rwa [hq] at this
    have hpow : ∀ t : ℕ, z ^ (2 ^ (3 * t)) = z := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [show 2 ^ (3 * (t + 1)) = 2 ^ (3 * t) * 8 by ring, pow_mul, ih, h8]
    have hr : z ^ (2 ^ (q % 3)) = z := by
      have e : 2 ^ q = 2 ^ (3 * (q / 3)) * 2 ^ (q % 3) := by
        rw [← pow_add, Nat.div_add_mod]
      rw [e, pow_mul, hpow] at hpc
      exact hpc
    have hlt : q % 3 < 3 := Nat.mod_lt _ (by norm_num)
    have hne : q % 3 ≠ 0 := fun h => h3q (Nat.dvd_of_mod_eq_zero h)
    interval_cases hm : q % 3
    · exact absurd rfl hne
    · have hr' : z ^ 2 = z := by simpa using hr
      have hz1 : z = 1 := by
        have : z * (z - 1) = 0 := by linear_combination hr'
        exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hz)
      rw [hz1] at h3
      have : (1 : F) = 0 := by linear_combination -h3
      exact one_ne_zero this
    · have hr' : z ^ 4 = z := by simpa using hr
      have : z ^ 2 = 0 := by linear_combination hr' - h4
      exact hz (pow_eq_zero_iff (by norm_num) |>.1 this)
  intro x y hxy
  have h := hadd (x - y) y
  simp only [sub_add_cancel] at h
  simp only at hxy
  have : (x - y) ^ 4 + (x - y) ^ 2 + (x - y) = 0 := by linear_combination hxy - h
  exact sub_eq_zero.1 (hker _ this)
