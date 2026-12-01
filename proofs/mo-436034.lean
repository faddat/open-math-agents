import OMAStatements.S_mo_436034
import Mathlib

namespace OMA.P436034

lemma step (k : ℕ) (hk : 1 ≤ k) :
    ((k + 1 : ℕ) : ℝ)⁻¹ ≤ Real.log ((k : ℝ) + 1) - Real.log k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [← Real.log_div (by positivity) hk0.ne']
  have h := Real.one_sub_inv_le_log_of_pos (x := ((k : ℝ) + 1) / k) (by positivity)
  have e : 1 - (((k : ℝ) + 1) / k)⁻¹ = ((k + 1 : ℕ) : ℝ)⁻¹ := by
    push_cast
    field_simp
    ring
  linarith

lemma diff (a : ℕ) (ha : 1 ≤ a) (d : ℕ) :
    (harmonic (a + d) : ℝ) - harmonic a ≤ Real.log ((a + d : ℕ) : ℝ) - Real.log a := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := step (a + d) (by omega)
    rw [show a + (d + 1) = (a + d) + 1 by ring, harmonic_succ]
    push_cast at h1 ih ⊢
    linarith

lemma harmonic_le_self (n : ℕ) : (harmonic n : ℝ) ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [harmonic_succ]
    push_cast
    have : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
    linarith

lemma harmonic_mono' {a b : ℕ} (h : a ≤ b) : (harmonic a : ℝ) ≤ harmonic b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show a + (d + 1) = (a + d) + 1 by ring, harmonic_succ]
    push_cast
    have : (0 : ℝ) ≤ ((a : ℝ) + d + 1)⁻¹ := by positivity
    linarith [ih (by omega)]

lemma exists_ge (x : ℝ) : ∃ k : ℕ, x ≤ (harmonic k : ℝ) := by
  refine ⟨⌈Real.exp x⌉₊, ?_⟩
  have h1 := log_add_one_le_harmonic ⌈Real.exp x⌉₊
  have h2 : Real.exp x ≤ (⌈Real.exp x⌉₊ : ℝ) + 1 := by
    linarith [Nat.le_ceil (Real.exp x)]
  have h3 : x ≤ Real.log ((⌈Real.exp x⌉₊ : ℝ) + 1) := by
    have := Real.log_le_log (Real.exp_pos x) h2
    rwa [Real.log_exp] at this
  push_cast at h1
  linarith

end OMA.P436034

open OMA.P436034 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_436034.main) := by
  intro h
  have ht := h 0 (1 / 2) le_rfl (by norm_num) (by norm_num)
  set C : ℕ → ℕ := fun n => ((Finset.Icc 1 n).filter
    (fun k => (0 : ℝ) ≤ Int.fract (harmonic k : ℝ) ∧ Int.fract (harmonic k : ℝ) < 1 / 2)).card
    with hC
  rw [Metric.tendsto_atTop] at ht
  obtain ⟨N, hN⟩ := ht (1 / 20) (by norm_num)
  have bnd : ∀ n, N ≤ n → 0 < n →
      (9 / 20 : ℝ) * n < C n ∧ (C n : ℝ) < 11 / 20 * n := by
    intro n hn hn0
    have h1 := hN n hn
    rw [Real.dist_eq, abs_sub_lt_iff] at h1
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    have e : ((C n : ℕ) : ℝ) / n = (C n : ℝ) / n := rfl
    constructor
    · have : (9 / 20 : ℝ) < (C n : ℝ) / n := by
        simp only [hC] at h1 ⊢; linarith
      rwa [lt_div_iff₀ hn'] at this
    · have : (C n : ℝ) / n < 11 / 20 := by
        simp only [hC] at h1 ⊢; linarith
      rwa [div_lt_iff₀ hn'] at this
  set m : ℕ := N + 20 with hm
  have exT : ∃ k : ℕ, (m : ℝ) ≤ harmonic k := exists_ge _
  have exU : ∃ k : ℕ, (m : ℝ) + 1 / 2 ≤ harmonic k := exists_ge _
  classical
  set T := Nat.find exT with hT
  set U := Nat.find exU with hU
  have hTspec : (m : ℝ) ≤ harmonic T := Nat.find_spec exT
  have hUspec : (m : ℝ) + 1 / 2 ≤ harmonic U := Nat.find_spec exU
  have hTU : T ≤ U := Nat.find_min' exT (by linarith)
  have hTm : m ≤ T := by
    have := harmonic_le_self T
    exact_mod_cast (le_trans hTspec this)
  have hT1 : 1 ≤ T := by omega
  have hn1 : (harmonic (T - 1) : ℝ) < m := by
    have := Nat.find_min exT (show T - 1 < T by omega)
    exact not_le.mp this
  have hbelow : ∀ k, k < U → (harmonic k : ℝ) < m + 1 / 2 := by
    intro k hk
    have := Nat.find_min exU hk
    exact not_le.mp this
  -- the block (T-1, U-1]
  set n1 := T - 1 with hn1def
  set n2 := U - 1 with hn2def
  have hn1N : N + 19 ≤ n1 := by omega
  have hn12 : n1 ≤ n2 := by omega
  -- ratio bound U ≥ 3/2 n1
  have hratio : (3 / 2 : ℝ) * n1 ≤ U := by
    by_contra hcon0
    have hcon := lt_of_not_ge hcon0
    have hn1pos : (0 : ℝ) < n1 := by
      have : (1 : ℕ) ≤ n1 := by omega
      exact_mod_cast (lt_of_lt_of_le one_pos this)
    have hd := diff n1 (by omega) (U - n1)
    rw [show n1 + (U - n1) = U by omega] at hd
    have hUpos : (0 : ℝ) < U := by
      have : (1 : ℕ) ≤ U := by omega
      exact_mod_cast (lt_of_lt_of_le one_pos this)
    have hl : Real.log (U : ℝ) - Real.log n1 ≤ (U : ℝ) / n1 - 1 := by
      rw [← Real.log_div hUpos.ne' hn1pos.ne']
      exact Real.log_le_sub_one_of_pos (by positivity)
    have hq : (U : ℝ) / n1 < 3 / 2 := by
      rw [div_lt_iff₀ hn1pos]; linarith
    linarith
  have hcount : C n1 + (n2 - n1) ≤ C n2 := by
    have hdisj : Disjoint ((Finset.Icc 1 n1).filter
        (fun k => (0 : ℝ) ≤ Int.fract (harmonic k : ℝ) ∧ Int.fract (harmonic k : ℝ) < 1 / 2))
        (Finset.Ioc n1 n2) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk1
      simp only [Finset.mem_Ioc] at hk2
      omega
    have hsub : (Finset.Icc 1 n1).filter
        (fun k => (0 : ℝ) ≤ Int.fract (harmonic k : ℝ) ∧ Int.fract (harmonic k : ℝ) < 1 / 2)
        ∪ Finset.Ioc n1 n2 ⊆ (Finset.Icc 1 n2).filter
        (fun k => (0 : ℝ) ≤ Int.fract (harmonic k : ℝ) ∧ Int.fract (harmonic k : ℝ) < 1 / 2) := by
      intro k hk
      rcases Finset.mem_union.mp hk with hk | hk
      · simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
        exact ⟨⟨hk.1.1, by omega⟩, hk.2⟩
      · simp only [Finset.mem_Ioc] at hk
        simp only [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨by omega, hk.2⟩, ?_⟩
        have hlo : (m : ℝ) ≤ harmonic k := le_trans hTspec (harmonic_mono' (by omega))
        have hhi : (harmonic k : ℝ) < m + 1 / 2 := hbelow k (by omega)
        have hfl : ⌊(harmonic k : ℝ)⌋ = (m : ℤ) := by
          rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
        rw [Int.fract, hfl]
        push_cast
        constructor <;> linarith
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Nat.card_Ioc] at this
    simpa [hC] using this
  have b1 := (bnd n1 (by omega) (by omega)).1
  have b2 := (bnd n2 (by omega) (by omega)).2
  have hc : ((C n1 : ℕ) : ℝ) + ((n2 : ℝ) - n1) ≤ C n2 := by
    have : ((C n1 + (n2 - n1) : ℕ) : ℝ) ≤ C n2 := by exact_mod_cast hcount
    rw [Nat.cast_add, Nat.cast_sub hn12] at this
    exact this
  have hU2 : (n2 : ℝ) = (U : ℝ) - 1 := by
    rw [hn2def, Nat.cast_sub (by omega)]; simp
  have hn1big : (19 : ℝ) ≤ n1 := by exact_mod_cast (show 19 ≤ n1 by omega)
  nlinarith
