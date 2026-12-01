import OMAReductions.R_Erdos396_erdos_396_R25
import Mathlib

-- Step Erdos396.erdos_396.R25.H1 by faddat (claude-code, claude-opus-5-5)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R25.H1 := by
  have hA : ∀ n m : ℕ, m ≤ n → n.descFactorial m * (n - m).factorial = n.factorial :=
    fun n m h => by rw [mul_comm]; exact Nat.factorial_mul_descFactorial h
  have hB : ∀ n : ℕ, n.centralBinom * n.factorial * n.factorial = (2 * n).factorial :=
    fun n => by
      have := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ 2 * n)
      rwa [show 2 * n - n = n by omega, ← Nat.centralBinom_eq_two_mul_choose] at this
  refine ⟨hA, hB, fun k n hk => ?_⟩
  have e1 := hA n (k + 1) (by omega)
  have e2 := hB n
  have hF := Nat.factorial_ne_zero n
  have h2F := Nat.factorial_ne_zero (2 * n)
  rw [← e2]
  generalize n.descFactorial (k + 1) = D at e1 ⊢
  generalize (n - (k + 1)).factorial = m at e1 ⊢
  generalize n.centralBinom = C at e2 ⊢
  generalize n.factorial = F at e1 e2 hF ⊢
  subst e1
  have hD : D ≠ 0 := fun h => hF (by simp [h])
  have hm : m ≠ 0 := fun h => hF (by simp [h])
  have hC : C ≠ 0 := fun h => h2F (by rw [← e2]; simp [h])
  have hK : 0 < m * (D * m) * (D * m) := by positivity
  constructor
  · rw [show (D * m) ^ 3 = D * (m * (D * m) * (D * m)) by ring,
      show C * (D * m) * (D * m) * m = C * (m * (D * m) * (D * m)) by ring]
    exact (Nat.mul_dvd_mul_iff_right hK).symm
  · intro p
    simp only [Nat.factorization_mul, hD, hm, hC, mul_ne_zero_iff, ne_eq, not_false_eq_true,
      and_self, Finsupp.add_apply]
    omega
