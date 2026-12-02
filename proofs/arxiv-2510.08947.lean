import OMAStatements.S_arxiv_2510_08947
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_08947.main := by
  intro d α q τ hd hα hq hqd h0 hrec
  have hd2 : (0 : ℝ) < (d : ℝ) - 2 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hqd' : q * ((d : ℝ) - 2) < (d : ℝ) - α := by
    have := (lt_div_iff₀ hd2).1 hqd
    linarith
  set δ := τ 1 - τ 0 with hδ
  have hδpos : 0 < δ := by
    rw [hδ, hrec 0, h0]
    nlinarith
  have hdiff : ∀ j, τ (j + 1) - τ j = q ^ j * δ := by
    intro j
    induction j with
    | zero => simp [hδ]
    | succ j ih =>
      rw [hrec (j + 1), hrec j, pow_succ]
      rw [hrec j] at ih
      nlinarith [ih]
  have hmono : StrictMono τ := by
    apply strictMono_nat_of_lt_succ
    intro j
    have := hdiff j
    have : 0 < q ^ j * δ := mul_pos (pow_pos hq j) hδpos
    linarith
  refine ⟨hmono, fun t ht hlim => ?_⟩
  have hex : ∃ j, t ≤ τ j := by
    by_cases hq1 : 1 ≤ q
    · have hlin : ∀ j : ℕ, τ 0 + j * δ ≤ τ j := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          have h1 := hdiff j
          have h2 : 1 ≤ q ^ j := one_le_pow₀ hq1
          push_cast
          nlinarith
      obtain ⟨n, hn⟩ := exists_nat_ge ((t - τ 0) / δ)
      refine ⟨n, ?_⟩
      have := (div_le_iff₀ hδpos).1 hn
      linarith [hlin n]
    · push Not at hq1
      have htL := hlim hq1
      set L := (2 - α) / (1 - q) with hL
      have hL' : L * (1 - q) = 2 - α := by rw [hL]; field_simp
      have hclosed : ∀ j : ℕ, τ j = L + q ^ j * (τ 0 - L) := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          rw [hrec j, ih, pow_succ]
          nlinarith [hL']
      have hpos : 0 < L - τ 0 := by linarith
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos (by linarith : 0 < L - t) hpos) hq1
      refine ⟨n, ?_⟩
      rw [hclosed n]
      have := (lt_div_iff₀ hpos).1 hn
      nlinarith
  classical
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex, ?_⟩
  · by_contra h
    push Not at h
    have h0' : Nat.find hex = 0 := by omega
    have := Nat.find_spec hex
    rw [h0'] at this
    linarith
  · have hne : Nat.find hex ≠ 0 := by
      intro h
      have := Nat.find_spec hex
      rw [h] at this
      linarith
    have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    push Not at this
    exact this
