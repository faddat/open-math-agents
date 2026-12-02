import OMAStatements.S_arxiv_2607_06773
import Mathlib

private lemma val_bound (r k d : ℕ) (hr : 3 ≤ r) (hodd : Odd r) (hd : 0 < d)
    (hdiv : 2 ^ k ∣ r ^ d - 1) :
    k + 1 ≤ padicValNat 2 (r ^ 2 - 1) + padicValNat 2 d := by
  have hr2 : ¬ 2 ∣ r := by rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.mpr hodd
  have h2r : 2 ∣ r - 1 := by
    obtain ⟨t, ht⟩ := hodd; omega
  have hpos : 1 ≤ r ^ d := Nat.one_le_pow _ _ (by omega)
  have lte := padicValNat.pow_two_sub_pow (x := r) (y := 1) (by omega) (by simpa using h2r) hr2
    (n := 2 * d) (by omega) (even_two_mul d)
  simp only [one_pow] at lte
  have hsq : r ^ 2 - 1 = (r + 1) * (r - 1) := by
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    apply Nat.sub_eq_of_eq_add; ring
  have hnz1 : r + 1 ≠ 0 := by omega
  have hnz2 : r - 1 ≠ 0 := by omega
  rw [hsq, padicValNat.mul hnz1 hnz2]
  rw [padicValNat.mul (by norm_num) (by omega)] at lte
  have hsplit : r ^ (2 * d) - 1 = (r ^ d - 1) * (r ^ d + 1) := by
    rw [pow_mul', sq]
    obtain ⟨t, ht⟩ : ∃ t, r ^ d = t + 1 := ⟨r ^ d - 1, by omega⟩
    rw [ht, Nat.add_sub_cancel]
    apply Nat.sub_eq_of_eq_add; ring
  have hA : r ^ d - 1 ≠ 0 := by
    intro h
    have : r ^ d = 1 := by omega
    rw [Nat.pow_eq_one] at this
    omega
  rw [hsplit, padicValNat.mul hA (by omega)] at lte
  have hk : k ≤ padicValNat 2 (r ^ d - 1) := by
    have := (padicValNat_dvd_iff_le (p := 2) hA).mp hdiv
    exact this
  have h1 : 1 ≤ padicValNat 2 (r ^ d + 1) := by
    apply one_le_padicValNat_of_dvd (by omega)
    have : Odd (r ^ d) := hodd.pow
    obtain ⟨t, ht⟩ := this
    exact ⟨t + 1, by omega⟩
  have h22 : padicValNat 2 2 = 1 := padicValNat_self
  omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_06773.main := by
  intro k r ℓ A hk hr hro hℓ
  set v := padicValNat 2 (r ^ 2 - 1)
  set S := (Finset.range (2 ^ k)).filter fun n => ℓ * (r : ℤ) ^ n ≡ A [ZMOD 2 ^ k]
  by_cases hkv : k < v
  · calc S.card ≤ (Finset.range (2 ^ k)).card := Finset.card_filter_le _ _
      _ = 2 ^ k := Finset.card_range _
      _ ≤ 2 ^ (v - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  push Not at hkv
  have hv1 : 1 ≤ v := by
    have hsq : Odd (r ^ 2) := hro.pow
    obtain ⟨t, ht⟩ := hsq
    have h9 : 3 ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left hr 2
    apply one_le_padicValNat_of_dvd (by omega)
    exact ⟨t, by omega⟩
  set M := 2 ^ (k + 1 - v)
  have hMpos : 0 < M := by positivity
  -- any two members differ by a multiple of M
  have key : ∀ n ∈ S, ∀ m ∈ S, n < m → M ∣ m - n := by
    intro n hn m hm hnm
    simp only [S, Finset.mem_filter] at hn hm
    have hmod : ℓ * (r : ℤ) ^ m ≡ ℓ * (r : ℤ) ^ n [ZMOD 2 ^ k] := hm.2.trans hn.2.symm
    have hdvdZ : (2 : ℤ) ^ k ∣ ℓ * (r : ℤ) ^ n * ((r : ℤ) ^ (m - n) - 1) := by
      have := (Int.ModEq.dvd hmod.symm)
      have e : ℓ * (r : ℤ) ^ m - ℓ * (r : ℤ) ^ n = ℓ * (r : ℤ) ^ n * ((r : ℤ) ^ (m - n) - 1) := by
        rw [show m = n + (m - n) by omega, pow_add]; simp only [Nat.add_sub_cancel_left]; ring
      rw [← e]; exact this
    have hodd' : Odd (ℓ * (r : ℤ) ^ n) := hℓ.mul (by exact_mod_cast hro.pow)
    obtain ⟨t, ht⟩ := hodd'
    have hcop : IsCoprime ((2 : ℤ) ^ k) (ℓ * (r : ℤ) ^ n) :=
      IsCoprime.pow_left ⟨-t, 1, by rw [ht]; ring⟩
    have h2 := hcop.dvd_of_dvd_mul_left hdvdZ
    have hpos : 1 ≤ r ^ (m - n) := Nat.one_le_pow _ _ (by omega)
    have h3 : 2 ^ k ∣ r ^ (m - n) - 1 := by
      have : ((r ^ (m - n) - 1 : ℕ) : ℤ) = (r : ℤ) ^ (m - n) - 1 := by push_cast [hpos]; ring
      rw [← this] at h2
      exact_mod_cast h2
    have hb := val_bound r k (m - n) hr hro (by omega) h3
    have hne : m - n ≠ 0 := by omega
    rw [padicValNat_dvd_iff_le hne]
    omega
  have hcard : 2 ^ k / M = 2 ^ (v - 1) := by
    rw [Nat.pow_div (by omega) (by norm_num)]
    congr 1; omega
  rw [← hcard]
  have hsub : ∀ n ∈ S, n / M ∈ Finset.range (2 ^ k / M) := by
    intro n hn
    simp only [S, Finset.mem_filter, Finset.mem_range] at hn ⊢
    have hMd : M ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
    exact Nat.div_lt_div_of_lt_of_dvd hMd hn.1
  calc S.card ≤ (Finset.range (2 ^ k / M)).card := by
        apply Finset.card_le_card_of_injOn (fun n => n / M) hsub
        intro n hn m hm he
        simp only at he
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · have h1 := Nat.le_of_dvd (by omega) (key n hn m hm h)
          have e1 := Nat.div_add_mod m M
          have e2 := Nat.div_add_mod n M
          rw [he] at e2
          have := Nat.mod_lt m hMpos
          omega
        · have h1 := Nat.le_of_dvd (by omega) (key m hm n hn h)
          have e1 := Nat.div_add_mod m M
          have e2 := Nat.div_add_mod n M
          rw [he] at e2
          have := Nat.mod_lt n hMpos
          omega
    _ = 2 ^ k / M := Finset.card_range _
