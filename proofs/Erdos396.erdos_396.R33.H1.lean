import OMAReductions.R_Erdos396_erdos_396_R33
import Mathlib

/-! (a) Kummer: if `p^e ∣ n + 1` then `n ≡ -1 (mod p^i)` for `i ≤ e`, so adding `n + n` in base `p`
carries at each of the first `e` digits (`Nat.factorization_choose'`). (b) If `p^e ∣ n + 1` and
`i + 1 < p^e` then `n - i = (n + 1) - (i + 1)` has the valuation of `i + 1`, so `descFactorial n (k+1)`
and `(k+1)!` have the same valuation. (c) combines (a) and (b). -/

namespace E396R33H1

theorem val_sub {p e N m : ℕ} (hp : p.Prime) (hN : p ^ e ∣ N) (hm0 : 0 < m) (hme : m < p ^ e)
    (hmN : m ≤ N) : (N - m).factorization p = m.factorization p := by
  have hNe : p ^ e ≤ N := Nat.le_of_dvd (by omega) hN
  have hNm : N - m ≠ 0 := by omega
  have hma : p ^ (m.factorization p) ∣ m := (hp.pow_dvd_iff_le_factorization (by omega)).2 le_rfl
  have hae : m.factorization p < e := by
    by_contra h
    push_neg at h
    have h3 : p ^ e ∣ m := (pow_dvd_pow p h).trans hma
    have := Nat.le_of_dvd hm0 h3
    omega
  have hNa : p ^ (m.factorization p) ∣ N := (pow_dvd_pow p hae.le).trans hN
  have h1 : p ^ (m.factorization p) ∣ N - m := Nat.dvd_sub hNa hma
  have h2 : ¬ p ^ (m.factorization p + 1) ∣ N - m := by
    intro h
    have hN1 : p ^ (m.factorization p + 1) ∣ N := (pow_dvd_pow p (Nat.succ_le_of_lt hae)).trans hN
    have h4 : p ^ (m.factorization p + 1) ∣ m := by
      have := Nat.dvd_sub hN1 h
      rwa [show N - (N - m) = m by omega] at this
    have := (hp.pow_dvd_iff_le_factorization (by omega)).1 h4
    omega
  have l1 := (hp.pow_dvd_iff_le_factorization hNm).1 h1
  have l2 : ¬ m.factorization p + 1 ≤ (N - m).factorization p :=
    fun h => h2 ((hp.pow_dvd_iff_le_factorization hNm).2 h)
  omega

theorem va {n p e : ℕ} (hp : p.Prime) (hdvd : p ^ e ∣ n + 1) :
    e ≤ (n.centralBinom).factorization p := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · exact Nat.zero_le _
  have hp1 := hp.one_lt
  have hpe : p ^ e ≤ n + 1 := Nat.le_of_dvd (by omega) hdvd
  have h2 : p ≤ p ^ e := Nat.le_self_pow (by omega) p
  have hlog : e ≤ Nat.log p (n + n) := Nat.le_log_of_pow_le hp1 (by omega)
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp (b := Nat.log p (n + n) + 1) (by omega)]
  calc e = (Finset.Ico 1 (e + 1)).card := by simp
    _ ≤ _ := by
      apply Finset.card_le_card
      intro i hi
      simp only [Finset.mem_Ico] at hi
      simp only [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨hi.1, by omega⟩, ?_⟩
      have hd : p ^ i ∣ n + 1 := (pow_dvd_pow p (by omega)).trans hdvd
      have hP : p ≤ p ^ i := Nat.le_self_pow (by omega) p
      have hP2 := hp.two_le
      have h0 := Nat.mod_eq_zero_of_dvd hd
      rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < p ^ i by omega)] at h0
      have hlt := Nat.mod_lt n (show 0 < p ^ i by omega)
      have hs : n % p ^ i + 1 = p ^ i := by
        by_contra hne
        have hlt2 : n % p ^ i + 1 < p ^ i := by
          generalize n % p ^ i = r at hne hlt ⊢
          omega
        rw [Nat.mod_eq_of_lt hlt2] at h0
        exact absurd h0 (Nat.succ_ne_zero _)
      generalize n % p ^ i = r at hs ⊢
      generalize p ^ i = P at hs hP ⊢
      omega

theorem vb {k n p e : ℕ} (hp : p.Prime) (hk : k + 1 < p ^ e) (hd : p ^ e ∣ n + 1) :
    k < n ∧ (n.descFactorial (k + 1)).factorization p = ((k + 1).factorial).factorization p := by
  have hle : p ^ e ≤ n + 1 := Nat.le_of_dvd (by omega) hd
  refine ⟨by omega, ?_⟩
  have hne : ∀ i ∈ Finset.range (k + 1), n - i ≠ 0 := by
    intro i hi
    simp only [Finset.mem_range] at hi
    omega
  rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod hne, Finset.sum_apply',
    ← Finset.prod_range_add_one_eq_factorial,
    Nat.factorization_prod (fun i _ => Nat.succ_ne_zero i), Finset.sum_apply']
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Finset.mem_range] at hi
  have := val_sub hp hd (m := i + 1) (by omega) (by omega) (by omega)
  rwa [show n + 1 - (i + 1) = n - i by omega] at this

end E396R33H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R33.H1 := by
  refine ⟨fun n p e hp hd => E396R33H1.va hp hd, fun k n p e hp hk hd => E396R33H1.vb hp hk hd, ?_⟩
  intro k B n hB h
  have hkp : ∀ p : ℕ, p.Prime →
      k + 1 < p ^ (max ((k + 1).factorial.factorization p) (Nat.log p (k + 1) + 1)) := by
    intro p hp
    exact lt_of_lt_of_le (Nat.lt_pow_succ_log_self hp.one_lt _)
      (Nat.pow_le_pow_right hp.pos (le_max_right _ _))
  refine ⟨(E396R33H1.vb Nat.prime_two (hkp 2 Nat.prime_two) (h 2 Nat.prime_two hB)).1,
    fun p hp hpB => ?_⟩
  have hd := h p hp hpB
  rw [(E396R33H1.vb hp (hkp p hp) hd).2]
  exact le_trans (le_max_left _ _) (E396R33H1.va hp hd)
