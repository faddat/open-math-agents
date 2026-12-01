import OMAReductions.R_oeis_a088249_R1
import Mathlib

open OMA.S_oeis_a088249 in
theorem OMA.solution : OMA.R_oeis_a088249_R1.H1 := by
  intro n hn h1 h3 hmsd hex
  obtain ⟨p, hp, hpal, hpre⟩ := hex
  set q := nthPrime n with hqdef
  have hqp : q.Prime := Nat.prime_nth_prime (n - 1)
  have hinj := Nat.nth_injective Nat.infinite_setOf_prime
  rcases List.eq_nil_or_concat (Nat.digits 10 q) with hnil | ⟨l, d, hl⟩
  · rw [Nat.digits_eq_nil_iff_eq_zero] at hnil
    rw [hnil] at hqp
    exact Nat.not_prime_zero hqp
  have hd : msd10 q = d := by
    simp [msd10, hl]
  rw [hd] at hmsd
  rw [hl, hpal] at hpre
  simp only [List.concat_eq_append, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append] at hpre
  have hp0 : 0 < p := hp.pos
  rw [Nat.digits_def' (by norm_num) hp0] at hpre
  obtain ⟨t, ht⟩ := hpre
  simp only [List.cons_append, List.cons.injEq] at ht
  obtain ⟨hdp, hrest⟩ := ht
  have hpd : p = 2 ∨ p = 5 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmsd
    rcases hmsd with h | h | h | h | h
    · left; exact ((Nat.Prime.eq_one_or_self_of_dvd hp 2 (by omega))).resolve_left (by norm_num) |>.symm
    · left; exact ((Nat.Prime.eq_one_or_self_of_dvd hp 2 (by omega))).resolve_left (by norm_num) |>.symm
    · right; exact ((Nat.Prime.eq_one_or_self_of_dvd hp 5 (by omega))).resolve_left (by norm_num) |>.symm
    · left; exact ((Nat.Prime.eq_one_or_self_of_dvd hp 2 (by omega))).resolve_left (by norm_num) |>.symm
    · left; exact ((Nat.Prime.eq_one_or_self_of_dvd hp 2 (by omega))).resolve_left (by norm_num) |>.symm
  have hl0 : l = [] := by
    have h10 : p / 10 = 0 := by rcases hpd with rfl | rfl <;> norm_num
    rw [h10, Nat.digits_zero] at hrest
    exact (by simpa using hrest : l = [] ∧ t = []).1
  rw [hl0] at hl
  have hqd : q = d := by
    have := Nat.ofDigits_digits 10 q
    rw [hl] at this
    simp [Nat.ofDigits] at this
    omega
  have hqv : q = 2 ∨ q = 5 := by rcases hpd with rfl | rfl <;> omega
  have hn1 : n - 1 ≠ 0 := by omega
  have hn3 : n - 1 ≠ 2 := by omega
  rcases hqv with h | h
  · rw [hqdef, nthPrime, ← Nat.nth_prime_zero_eq_two] at h
    exact hn1 (hinj h)
  · rw [hqdef, nthPrime, ← Nat.nth_prime_two_eq_five] at h
    exact hn3 (hinj h)
