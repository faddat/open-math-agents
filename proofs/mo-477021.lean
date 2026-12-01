import OMAStatements.S_mo_477021
import Mathlib

namespace OMA.P477021

lemma strictMono_add {φ : ℕ → ℕ} (hφ : StrictMono φ) (a b : ℕ) : φ a + b ≤ φ (a + b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have := hφ (show a + b < a + b + 1 by omega)
    rw [show a + (b + 1) = a + b + 1 by ring]
    omega

lemma recur (n : ℕ) (x : Fin n → ℝ) (ε : ℝ) (hε : 0 < ε) (M : ℕ) :
    ∃ d : ℕ, M ≤ d ∧ ∃ m : Fin n → ℤ, ∀ k, |(d : ℝ) * x k - m k| < ε := by
  let u : ℕ → (Fin n → ℝ) := fun j k => Int.fract ((j : ℝ) * x k)
  have hu : ∀ j, u j ∈ Set.Icc (0 : Fin n → ℝ) 1 := fun j =>
    ⟨fun k => Int.fract_nonneg _, fun k => (Int.fract_lt_one _).le⟩
  obtain ⟨a, -, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hu
  obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff'.1 hlim.cauchySeq) ε hε
  have hle := strictMono_add hφ N M
  refine ⟨φ (N + M) - φ N, by omega, fun k => ⌊(φ (N + M) : ℝ) * x k⌋ - ⌊(φ N : ℝ) * x k⌋,
    fun k => ?_⟩
  have hd := hN (N + M) (by omega)
  have hk := (dist_le_pi_dist (u (φ (N + M))) (u (φ N)) k).trans_lt hd
  rw [Real.dist_eq] at hk
  simp only [u, Int.fract] at hk
  have hc : ((φ (N + M) - φ N : ℕ) : ℝ) = (φ (N + M) : ℝ) - φ N := by
    rw [Nat.cast_sub (by omega)]
  rw [hc]
  push_cast
  refine lt_of_eq_of_lt ?_ hk
  congr 1
  ring

theorem solution : type_of% @OMA.S_mo_477021.main := by
  intro n x hx
  classical
  let g : Fin n → ℝ := fun k => if 0 < x k ∧ x k < 1 then min (x k) (1 - x k) else 1
  have hg : ∀ k, 0 < g k := by
    intro k
    simp only [g]
    split_ifs with h
    · exact lt_min h.1 (by linarith [h.2])
    · exact one_pos
  let S : Finset ℝ := insert 1 (Finset.univ.image g)
  have hSne : S.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  set δ := S.min' hSne with hδdef
  have hδpos : 0 < δ := by
    have hm := Finset.min'_mem S hSne
    rw [← hδdef] at hm
    rcases Finset.mem_insert.1 hm with h | h
    · rw [h]; exact one_pos
    · obtain ⟨k, -, hk⟩ := Finset.mem_image.1 h
      rw [← hk]; exact hg k
  have hδg : ∀ k, δ ≤ g k := fun k =>
    Finset.min'_le S (g k) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem g (Finset.mem_univ k)))
  have hδ1 : δ ≤ 1 := Finset.min'_le S 1 (Finset.mem_insert_self _ _)
  -- distance from an interior point to the integers
  have hfar : ∀ k, 0 < x k → x k < 1 → ∀ j : ℤ, δ ≤ |x k - j| := by
    intro k h0 h1 j
    have hgk : g k = min (x k) (1 - x k) := by simp [g, h0, h1]
    have := hδg k
    rw [hgk] at this
    rcases le_or_gt j 0 with hj | hj
    · have hj' : (j : ℝ) ≤ 0 := by exact_mod_cast hj
      rw [abs_of_pos (by linarith)]
      linarith [min_le_left (x k) (1 - x k)]
    · have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
      rw [abs_of_neg (by linarith)]
      linarith [min_le_right (x k) (1 - x k)]
  refine ⟨δ / 2, by positivity, ?_⟩
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  obtain ⟨d, hd, m, hm⟩ := recur n x (δ / 2) (by positivity) B
  have hmem : d + 1 ∈ {L : ℕ | 0 < L ∧ ∀ k : Fin n, ∀ l ∈ Finset.Icc 1 (L - 1),
      δ / 2 / (L : ℝ) ≤ |x k - (l : ℝ) / (L : ℝ)|} := by
    refine ⟨by omega, fun k l hl => ?_⟩
    simp only [Finset.mem_Icc] at hl
    have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl.1
    have hld : (l : ℝ) ≤ d := by exact_mod_cast (by omega : l ≤ d)
    have hL : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
    have heq : x k - (l : ℝ) / ((d + 1 : ℕ) : ℝ) =
        (((d + 1 : ℕ) : ℝ) * x k - l) / ((d + 1 : ℕ) : ℝ) := by
      field_simp
    rw [heq, abs_div, abs_of_pos hL]
    apply div_le_div_of_nonneg_right _ hL.le
    push_cast
    obtain ⟨h0, h1⟩ := hx k
    rcases eq_or_lt_of_le h0 with h0' | h0'
    · rw [← h0']
      rw [mul_zero, zero_sub, abs_neg, abs_of_pos (by linarith)]
      linarith
    rcases eq_or_lt_of_le h1 with h1' | h1'
    · rw [h1', mul_one, abs_of_pos (by linarith)]
      linarith
    · have h1 := hfar k h0' h1' ((l : ℤ) - m k)
      have h2 := hm k
      have e : ((d : ℝ) + 1) * x k - l = (x k - (((l : ℤ) - m k : ℤ) : ℝ)) + ((d : ℝ) * x k - m k) := by
        push_cast; ring
      rw [e]
      have := abs_sub_abs_le_abs_sub (x k - (((l : ℤ) - m k : ℤ) : ℝ)) (-((d : ℝ) * x k - m k))
      rw [sub_neg_eq_add, abs_neg] at this
      linarith
  have := hB hmem
  omega

end OMA.P477021

theorem OMA.solution : type_of% @OMA.S_mo_477021.main := OMA.P477021.solution
