import OMAStatements.S_mo_11349
import Mathlib

-- Infinite descent: in an integer solution of a^3 + 2 b^3 + 4 c^3 = 0, a is even, then b, then c,
-- and halving all three gives a smaller solution. Rational solutions are cleared of denominators.

namespace OMA.P_mo_11349

theorem even_of_cube {a : ℤ} (h : (2 : ℤ) ∣ a ^ 3) : (2 : ℤ) ∣ a :=
  Int.prime_two.dvd_of_dvd_pow h

theorem int_case : ∀ n : ℕ, ∀ a b c : ℤ, a.natAbs + b.natAbs + c.natAbs = n →
    a ^ 3 + 2 * b ^ 3 + 4 * c ^ 3 = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b c hn h
    obtain ⟨a1, rfl⟩ : (2 : ℤ) ∣ a := even_of_cube ⟨-(b ^ 3 + 2 * c ^ 3), by linarith⟩
    obtain ⟨b1, rfl⟩ : (2 : ℤ) ∣ b := even_of_cube ⟨-(c ^ 3 + 2 * a1 ^ 3), by linarith⟩
    obtain ⟨c1, rfl⟩ : (2 : ℤ) ∣ c := even_of_cube ⟨-(a1 ^ 3 + 2 * b1 ^ 3), by linarith⟩
    have h1 : a1 ^ 3 + 2 * b1 ^ 3 + 4 * c1 ^ 3 = 0 := by linarith
    by_cases hz : a1 = 0 ∧ b1 = 0 ∧ c1 = 0
    · obtain ⟨rfl, rfl, rfl⟩ := hz; simp
    · exfalso
      have hm : a1.natAbs + b1.natAbs + c1.natAbs < n := by
        rw [← hn]
        simp only [Int.natAbs_mul]
        have : 0 < a1.natAbs + b1.natAbs + c1.natAbs := by
          by_contra h0
          apply hz
          omega
        simp only [Int.reduceAbs] at *
        omega
      exact hz (ih _ hm a1 b1 c1 rfl h1)

end OMA.P_mo_11349

theorem OMA.solution : type_of% @OMA.S_mo_11349.main := by
  intro x y z h
  set D : ℤ := (x.den : ℤ) * y.den * z.den with hD
  have hD0 : (D : ℚ) ≠ 0 := by
    rw [hD]; push_cast; positivity
  have ha : ((x.num * (y.den * z.den) : ℤ) : ℚ) = x * D := by
    rw [hD]; push_cast
    rw [← Rat.mul_den_eq_num x]; ring
  have hb : ((y.num * (x.den * z.den) : ℤ) : ℚ) = y * D := by
    rw [hD]; push_cast
    rw [← Rat.mul_den_eq_num y]; ring
  have hc : ((z.num * (x.den * y.den) : ℤ) : ℚ) = z * D := by
    rw [hD]; push_cast
    rw [← Rat.mul_den_eq_num z]; ring
  have hq : ((x.num * (y.den * z.den) : ℤ) : ℚ) ^ 3 + 2 * ((y.num * (x.den * z.den) : ℤ) : ℚ) ^ 3
      + 4 * ((z.num * (x.den * y.den) : ℤ) : ℚ) ^ 3 = 0 := by
    rw [ha, hb, hc]
    have : (x * D) ^ 3 + 2 * (y * D) ^ 3 + 4 * (z * D) ^ 3 = (x ^ 3 + 2 * y ^ 3 + 4 * z ^ 3) * D ^ 3 := by
      ring
    rw [this, h, zero_mul]
  have hz : (x.num * (y.den * z.den)) ^ 3 + 2 * (y.num * (x.den * z.den)) ^ 3
      + 4 * (z.num * (x.den * y.den)) ^ 3 = 0 := by
    exact_mod_cast hq
  obtain ⟨h1, h2, h3⟩ := OMA.P_mo_11349.int_case _ _ _ _ rfl hz
  refine ⟨?_, ?_, ?_⟩
  · have : x * D = 0 := by rw [← ha, h1]; simp
    exact (mul_eq_zero.mp this).resolve_right hD0
  · have : y * D = 0 := by rw [← hb, h2]; simp
    exact (mul_eq_zero.mp this).resolve_right hD0
  · have : z * D = 0 := by rw [← hc, h3]; simp
    exact (mul_eq_zero.mp this).resolve_right hD0
