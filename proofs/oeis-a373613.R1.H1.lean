import OMAReductions.R_oeis_a373613_R1
import Mathlib

open OMA.S_oeis_a373613

lemma OMA.A373.odd_np (p : ℕ) (hodd : p % 2 = 1) (h3 : 3 ≤ p) : ¬ IsPractical p := by
  rintro ⟨_, hP⟩
  obtain ⟨s, hs, hsum⟩ := hP 2 (by omega)
  have hle : ∀ d ∈ s, d = 1 := by
    intro d hd
    have hdp : d ∣ p := Nat.dvd_of_mem_divisors (hs hd)
    have hd2 : d ≤ 2 := hsum ▸ Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) hd
    have hdpos : 0 < d := Nat.pos_of_mem_divisors (hs hd)
    have hne2 : d ≠ 2 := by
      rintro rfl
      omega
    omega
  have : ∑ d ∈ s, d ≤ ∑ d ∈ ({1} : Finset ℕ), d := by
    apply Finset.sum_le_sum_of_subset
    intro d hd
    rw [Finset.mem_singleton]
    exact hle d hd
  simp at this
  omega

lemma OMA.A373.even_np (a m : ℕ) (hm : m % 2 = 1) (hm3 : 3 ≤ m)
    (hj : ∀ j, 2 ≤ j → j ≤ 2 ^ (a + 1) → ¬ j ∣ m) : ¬ IsPractical (2 ^ a * m) := by
  rintro ⟨hpos, hP⟩
  have hM : 2 ^ (a + 1) < 2 ^ a * m := by
    rw [pow_succ]; have := Nat.one_le_two_pow (n := a); nlinarith
  obtain ⟨s, hs, hsum⟩ := hP (2 ^ (a + 1)) hM
  have hsub : s ⊆ (2 ^ a).divisors := by
    intro d hd
    have hdp : d ∣ 2 ^ a * m := Nat.dvd_of_mem_divisors (hs hd)
    have hdle : d ≤ 2 ^ (a + 1) := hsum ▸ Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) hd
    obtain ⟨y, z, hy, hz, rfl⟩ := Nat.dvd_mul.1 hdp
    have hzpos : 0 < z := Nat.pos_of_ne_zero (by rintro rfl; simp at hdp; omega)
    have hypos : 0 < y := Nat.pos_of_ne_zero (by rintro rfl; simp at hdp; omega)
    have hz1 : z = 1 := by
      by_contra hz1
      have hz2 : 2 ≤ z := by omega
      have : z ≤ 2 ^ (a + 1) := le_trans (Nat.le_mul_of_pos_left z hypos) hdle
      exact hj z hz2 this hz
    subst hz1
    rw [mul_one]
    exact Nat.mem_divisors.2 ⟨hy, by positivity⟩
  have h1 := Finset.sum_le_sum_of_subset (f := fun d => d) hsub
  have h2 : ∑ d ∈ (2 ^ a).divisors, d = ∑ i ∈ Finset.range (a + 1), 2 ^ i := by
    rw [Nat.sum_divisors_prime_pow Nat.prime_two]
  have h3 : ∑ i ∈ Finset.range (a + 1), 2 ^ i = 2 ^ (a + 1) - 1 := by
    have := Nat.geomSum_eq (le_refl 2) (a + 1)
    simpa using this
  rw [hsum, h2, h3] at h1
  have : 1 ≤ 2 ^ (a + 1) := Nat.one_le_two_pow
  omega

def OMA.A373.chk (k : ℕ) : Bool :=
  let p := 13613213 - k * (4 * k - 3)
  (p % 2 == 1 && 3 ≤ p) ||
    (List.range 13).any (fun a => p % 2 ^ a == 0 && (p / 2 ^ a) % 2 == 1 && 3 ≤ p / 2 ^ a &&
      (List.range (2 ^ (a + 1) + 1)).all (fun j => j < 2 || (p / 2 ^ a) % j != 0))

lemma OMA.A373.chk_all : ∀ k < 1846, OMA.A373.chk k = true := by decide +kernel

lemma OMA.A373.sound (k : ℕ) (h : OMA.A373.chk k = true) :
    ¬ IsPractical (13613213 - k * (4 * k - 3)) := by
  set p := 13613213 - k * (4 * k - 3) with hp
  unfold OMA.A373.chk at h
  simp only [← hp, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.any_eq_true, List.mem_range, List.all_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true] at h
  rcases h with ⟨h1, h2⟩ | ⟨a, _, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩
  · exact OMA.A373.odd_np p h1 h2
  · have hpm : p = 2 ^ a * (p / 2 ^ a) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h1)).symm
    rw [hpm]
    refine OMA.A373.even_np a (p / 2 ^ a) h2 h3 (fun j hj2 hjT hjd => ?_)
    have := h4 j (by omega)
    rcases this with h5 | h5
    · simp at h5; omega
    · exact h5 (Nat.eq_zero_of_dvd_of_lt (by omega) (by omega) |> fun _ => Nat.mod_eq_zero_of_dvd hjd)

theorem OMA.solution : OMA.R_oeis_a373613_R1.H1 := by
  show 13613213 ∈ S
  refine ⟨by norm_num, ?_⟩
  rintro ⟨p, k, hp, he⟩
  have hk : k < 1846 := by
    by_contra hk
    push Not at hk
    have : 1846 * (4 * 1846 - 3) ≤ k * (4 * k - 3) :=
      Nat.mul_le_mul hk (by omega)
    omega
  have := OMA.A373.sound k (OMA.A373.chk_all k hk)
  rw [show 13613213 - k * (4 * k - 3) = p by omega] at this
  exact this hp
