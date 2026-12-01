import OMAStatements.S_arxiv_2306_09842
import Mathlib

open Finset ArithmeticFunction

namespace OMA.P_arxiv_2306_09842

variable {R : Type*} [CommRing R]

def lift (f : ℕ → R) : ArithmeticFunction R := ⟨fun n => if n = 0 then 0 else f n, by simp⟩

lemma lift_apply (f : ℕ → R) {n : ℕ} (hn : n ≠ 0) : lift f n = f n := by
  simp [lift, hn]

lemma lift_mult (f : ℕ →* R) : (lift (f : ℕ → R)).IsMultiplicative := by
  refine ⟨by simp [lift], fun {m n} _ => ?_⟩
  by_cases hm : m = 0
  · simp [lift, hm]
  by_cases hn : n = 0
  · simp [lift, hn]
  rw [lift_apply _ (mul_ne_zero hm hn), lift_apply _ hm, lift_apply _ hn, map_mul]

def gHom (φ : ℕ →* R) (k : ℕ) : ℕ →* R where
  toFun d := φ d * (d : R) ^ (k - 1)
  map_one' := by simp
  map_mul' a b := by simp only [map_mul, Nat.cast_mul, mul_pow]; ring

lemma sigma_eq (ψ φ : ℕ →* R) (k n : ℕ) (hn : n ≠ 0) :
    OMA.S_arxiv_2306_09842.sigma ψ φ k n = (lift (ψ : ℕ → R) * lift (gHom φ k : ℕ → R)) n := by
  rw [mul_apply, Nat.sum_divisorsAntidiagonal' (fun a b => lift (ψ : ℕ → R) a *
    lift (gHom φ k : ℕ → R) b)]
  unfold OMA.S_arxiv_2306_09842.sigma
  apply sum_congr rfl
  intro d hd
  have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
  have hnd : n / d ≠ 0 := by
    have := Nat.div_pos (Nat.divisor_le hd) (Nat.pos_of_ne_zero hd0)
    omega
  rw [lift_apply _ hnd, lift_apply _ hd0]
  simp only [gHom, MonoidHom.coe_mk, OneHom.coe_mk]
  ring

end OMA.P_arxiv_2306_09842

open OMA.P_arxiv_2306_09842 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2306_09842.main := by
  intro R _ ψ φ k n p hp hn
  set F := lift (ψ : ℕ → R) * lift (gHom φ k : ℕ → R) with hFdef
  have hFm : F.IsMultiplicative := (lift_mult ψ).mul (lift_mult (gHom φ k))
  set x := ψ p with hx
  set y := gHom φ k p with hy
  have hy' : y = φ p * (p : R) ^ (k - 1) := rfl
  have hpow : ∀ b, F (p ^ b) = ∑ i ∈ range (b + 1), x ^ (b - i) * y ^ i := by
    intro b
    rw [← sigma_eq ψ φ k _ (pow_ne_zero _ hp.ne_zero)]
    unfold OMA.S_arxiv_2306_09842.sigma
    rw [Nat.sum_divisors_prime_pow hp]
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    rw [Nat.pow_div (by omega) hp.pos, map_pow]
    have : (gHom φ k) (p ^ i) = y ^ i := map_pow _ _ _
    simp only [gHom, MonoidHom.coe_mk, OneHom.coe_mk] at this
    rw [mul_assoc, this]
  have hrec : ∀ b, (∑ i ∈ range (b + 2), x ^ (b + 1 - i) * y ^ i) =
      x * ∑ i ∈ range (b + 1), x ^ (b - i) * y ^ i + y ^ (b + 1) := by
    intro b
    rw [sum_range_succ, mul_sum, Nat.sub_self, pow_zero, one_mul]
    congr 1
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    rw [show b + 1 - i = (b - i) + 1 by omega, pow_succ]
    ring
  obtain ⟨a, m, hpm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.one_lt.ne'
  have hm0 : m ≠ 0 := by rintro rfl; simp at hn
  have hcop : ∀ b, Nat.Coprime (p ^ b) m := fun b =>
    Nat.Coprime.pow_left b ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpm)
  have hsig : ∀ b, OMA.S_arxiv_2306_09842.sigma ψ φ k (p ^ b * m) = F (p ^ b) * F m := by
    intro b
    rw [sigma_eq ψ φ k _ (mul_ne_zero (pow_ne_zero _ hp.ne_zero) hm0)]
    exact hFm.map_mul_of_coprime (hcop b)
  have e1 : p ^ a * m * p = p ^ (a + 1) * m := by ring
  rw [e1, hsig, hsig]
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have hnd : ¬ p ∣ p ^ 0 * m := by simpa using hpm
    rw [if_neg hnd, hpow, hpow]
    simp [sum_range_succ]
    rw [hy']
  · obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
    have hd : p ∣ p ^ (c + 1) * m := Dvd.dvd.mul_right (dvd_pow_self p (by omega)) m
    rw [if_pos hd]
    have e2 : p ^ (c + 1) * m / p = p ^ c * m := by
      rw [pow_succ, mul_comm (p ^ c) p, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
    rw [e2, hsig, hpow, hpow, hpow]
    have r1 := hrec (c + 1)
    have r2 := hrec c
    simp only [show c + 1 + 2 = c + 2 + 1 from rfl, show c + 1 + 1 = c + 2 from rfl] at r1
    have hxy : x * φ p * (p : R) ^ (k - 1) = x * y := by rw [hy']; ring
    rw [hxy]
    linear_combination F m * r1 - y * F m * r2 +
      F m * (∑ i ∈ range (c + 2), x ^ (c + 1 - i) * y ^ i) * hy'
