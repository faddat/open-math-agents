import OMAReductions.R_mo_280123_R1
import Mathlib

theorem OMA.solution : OMA.R_mo_280123_R1.H1 := by
  intro m n k hm hn ⟨a, b, ha, hb, hk, hp, h2⟩
  have hg : Nat.gcd k (m + n) ∣ m * a ^ 2 + n * b ^ 2 := by
    have h1 : (Nat.gcd k (m + n) : ℤ) ∣ (k : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
    have h2' : (Nat.gcd k (m + n) : ℤ) ∣ ((m + n : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
    have e : ((m * a ^ 2 + n * b ^ 2 : ℕ) : ℤ)
        = (m : ℤ) * ((a : ℤ) - b) * (k : ℤ) + ((m + n : ℕ) : ℤ) * (b : ℤ) ^ 2 := by
      subst hk; push_cast; ring
    have : (Nat.gcd k (m + n) : ℤ) ∣ ((m * a ^ 2 + n * b ^ 2 : ℕ) : ℤ) := by
      rw [e]; exact dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_left h2' _)
    exact Int.natCast_dvd_natCast.mp this
  rcases (Nat.dvd_prime hp).mp hg with h | h
  · exact h
  · exfalso
    have hpk : m * a ^ 2 + n * b ^ 2 ∣ k := h ▸ Nat.gcd_dvd_left _ _
    have hle : m * a ^ 2 + n * b ^ 2 ≤ k := Nat.le_of_dvd (by omega) hpk
    have h3 : a ^ 2 ≤ m * a ^ 2 := Nat.le_mul_of_pos_left _ hm
    have h4 : b ^ 2 ≤ n * b ^ 2 := Nat.le_mul_of_pos_left _ hn
    have h5 : 2 * a ≤ a ^ 2 + 1 := by nlinarith
    have h6 : 2 * b ≤ b ^ 2 + 1 := by nlinarith
    omega
