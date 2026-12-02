import OMAReductions.R_Erdos1052_erdos_1052_R32
import Mathlib

-- Step Erdos1052.erdos_1052.R32.H1: primes r = 7 (mod 8) never divide 1 + 2 ^ a, the r-adic
-- valuation of n as a sum over the other odd prime factors, and the non-residue donor law.
-- Credit: @faddat (helper lemmas from our own Erdos1052.erdos_1052.R33.H1 proof)

/-!
If an odd prime `r` divides `1 + 2 ^ a` then `r % 8` is 1, 3 or 5 (`-1` or `-2` is a square mod
`r`), so `r = 7 (mod 8)` never does. The valuation at `r` of `∏ (1 + p ^ e) = 2 n` is a sum in which
the terms `p = 2` and `p = r` vanish. If `r ∣ 1 + p ^ e` then `p ^ e = -1` in `ZMod r`; since
`r = 3 (mod 4)`, `-1` is not a square, so `e` is odd and `p` is not a square.
-/

namespace OMAE1052R32H1

lemma two_pow_eq (a r : ℕ) [Fact r.Prime] (h : r ∣ 1 + 2 ^ a) : (2 : ZMod r) ^ a = -1 := by
  have h0 : ((1 + 2 ^ a : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at h0
  linear_combination h0

lemma part1 (a r : ℕ) (ha : 1 ≤ a) (hr : r.Prime) (h : r ∣ 1 + 2 ^ a) :
    (r % 8 = 1 ∨ r % 8 = 3 ∨ r % 8 = 5) ∧ (r % 8 = 3 → a % 2 = 1) ∧
    (r % 8 = 5 → a % 4 = 2) ∧ (4 ∣ a → r % 8 = 1) := by
  haveI := Fact.mk hr
  have hr2 : r ≠ 2 := by
    rintro rfl
    have h2 : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    omega
  have hodd : r % 2 = 1 := Nat.odd_iff.mp (hr.odd_of_ne_two hr2)
  have hx := two_pow_eq a r h
  have heven : a % 2 = 0 → r % 4 ≠ 3 := by
    intro he
    obtain ⟨b, rfl⟩ : ∃ b, a = 2 * b := ⟨a / 2, by omega⟩
    apply ZMod.mod_four_ne_three_of_sq_eq_neg_one (y := (2 : ZMod r) ^ b)
    rw [← pow_mul, mul_comm]; exact hx
  have hoddc : a % 2 = 1 → r % 8 = 1 ∨ r % 8 = 3 := by
    intro ho
    obtain ⟨b, rfl⟩ : ∃ b, a = 2 * b + 1 := ⟨a / 2, by omega⟩
    apply (ZMod.exists_sq_eq_neg_two_iff hr2).mp
    refine ⟨(2 : ZMod r) ^ (b + 1), ?_⟩
    rw [← pow_two, ← pow_mul]
    have : (2 : ZMod r) ^ ((b + 1) * 2) = 2 * 2 ^ (2 * b + 1) := by
      rw [← pow_succ']; ring_nf
    rw [this, hx]; ring
  have hfour : 4 ∣ a → r % 8 = 1 := by
    rintro ⟨c, rfl⟩
    have h4 : ((2 : ZMod r) ^ c) ^ 4 = -1 := by rw [← pow_mul, mul_comm]; exact hx
    have hm1 : r % 4 ≠ 3 := by
      apply ZMod.mod_four_ne_three_of_sq_eq_neg_one (y := ((2 : ZMod r) ^ c) ^ 2)
      rw [← pow_mul]; exact h4
    have hm2 : r % 8 = 1 ∨ r % 8 = 3 := by
      apply (ZMod.exists_sq_eq_neg_two_iff hr2).mp
      refine ⟨(2 : ZMod r) ^ c * (1 + ((2 : ZMod r) ^ c) ^ 2), ?_⟩
      linear_combination (-(((2 : ZMod r) ^ c) ^ 2) - 2) * h4
    omega
  refine ⟨?_, ?_, ?_, hfour⟩
  · rcases Nat.mod_two_eq_zero_or_one a with he | ho
    · have := heven he; omega
    · have := hoddc ho; omega
  · intro h3
    rcases Nat.mod_two_eq_zero_or_one a with he | ho
    · have := heven he; omega
    · exact ho
  · intro h5
    rcases Nat.mod_two_eq_zero_or_one a with he | ho
    · by_contra hne
      have := hfour (by omega)
      omega
    · have := hoddc ho; omega

lemma donor (r p e : ℕ) (hr : r.Prime) (h7 : r % 8 = 7) (h : r ∣ 1 + p ^ e) :
    ¬ IsSquare (p : ZMod r) ∧ Odd e := by
  haveI := Fact.mk hr
  have h0 : ((1 + p ^ e : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at h0
  have hx : (p : ZMod r) ^ e = -1 := by linear_combination h0
  have h4 : r % 4 = 3 := by omega
  constructor
  · rintro ⟨y, hy⟩
    apply ZMod.mod_four_ne_three_of_sq_eq_neg_one (y := y ^ e) _ h4
    rw [← pow_mul, mul_comm, pow_mul, sq, ← hy, hx]
  · rcases Nat.even_or_odd e with ⟨b, rfl⟩ | ho
    · exfalso
      apply ZMod.mod_four_ne_three_of_sq_eq_neg_one (y := (p : ZMod r) ^ b) _ h4
      rw [← pow_mul, mul_two]; exact hx
    · exact ho

end OMAE1052R32H1

open OMAE1052R32H1 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R32.H1 := by
  intro n hn ha hprod hsig q hq hq8
  have hq2 : q ≠ 2 := by rintro rfl; norm_num at hq8
  have hn0 : n ≠ 0 := by omega
  have hnd : ¬ q ∣ 1 + 2 ^ n.factorization 2 := by
    intro hd
    have := (part1 _ q ha hq hd).1
    omega
  have hval : n.factorization q =
      ∑ p ∈ (n.primeFactors.erase 2).erase q, (1 + p ^ n.factorization p).factorization q := by
    have hprod := hsig
    have hfac : (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization q =
        ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization q := by
      rw [Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply]
    rw [hprod, Nat.factorization_mul (by norm_num) hn0, Finsupp.add_apply,
      Nat.Prime.factorization Nat.prime_two, Finsupp.single_apply, if_neg (Ne.symm hq2),
      zero_add] at hfac
    have hfq : (1 + q ^ n.factorization q).factorization q = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      rcases Nat.eq_zero_or_pos (n.factorization q) with h0 | hpos
      · rw [h0, pow_zero] at hd
        have := Nat.le_of_dvd (by norm_num) hd
        have := hq.two_le
        interval_cases q <;> simp_all
      · have h1 : q ∣ q ^ n.factorization q := dvd_pow_self q (by omega)
        have h2 : q ∣ 1 := (Nat.dvd_add_right h1).mp (by rwa [add_comm] at hd)
        exact hq.one_lt.ne' (Nat.dvd_one.mp h2)
    have hf2 : (1 + 2 ^ n.factorization 2).factorization q = 0 :=
      Nat.factorization_eq_zero_of_not_dvd hnd
    rw [hfac, Finset.sum_erase (f := fun p => (1 + p ^ n.factorization p).factorization q)
        (n.primeFactors.erase 2) hfq,
      Finset.sum_erase (f := fun p => (1 + p ^ n.factorization p).factorization q)
        n.primeFactors hf2]
  have hdon : ∀ p ∈ (n.primeFactors.erase 2).erase q, q ∣ 1 + p ^ n.factorization p →
      ¬ IsSquare (p : ZMod q) ∧ Odd (n.factorization p) :=
    fun p _ h => donor q p _ hq hq8 h
  refine ⟨hnd, hval, hdon, fun hqn => ?_⟩
  have hpos : 1 ≤ n.factorization q := (hq.dvd_iff_one_le_factorization hn0).mp hqn
  rw [hval] at hpos
  obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : (∑ p ∈ (n.primeFactors.erase 2).erase q,
    (1 + p ^ n.factorization p).factorization q) ≠ 0)
  have hd : q ∣ 1 + p ^ n.factorization p := by
    by_contra hc
    exact hne (Nat.factorization_eq_zero_of_not_dvd hc)
  exact ⟨p, hp, (hdon p hp hd).1, (hdon p hp hd).2, hd⟩
