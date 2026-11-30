import OMAStatements.S_mo_470620

-- Credit: @faddat

open OMA.S_mo_470620 Filter

theorem mo470620_aux_poly (w : ℝ) (h0 : 0 ≤ w) (h1 : w ≤ 1) :
    w ^ 2 - w ^ 4 ≤ 9 / 20 * (w - w ^ 100) := by
  have e : w - w ^ 100 = w * (1 - w ^ 99) := by ring
  rw [e]
  by_cases hc : w ^ 99 ≤ 1 / 8
  · have h3 : 0 ≤ w ^ 3 - w + 63 / 160 := by
      nlinarith [mul_nonneg (sq_nonneg (w - 29 / 50)) (by linarith : (0 : ℝ) ≤ w + 29 / 25)]
    have h4 : w * (7 / 8) ≤ w * (1 - w ^ 99) :=
      mul_le_mul_of_nonneg_left (by linarith) h0
    nlinarith [mul_nonneg h0 h3]
  · have hc' : 1 / 8 < w ^ 99 := not_le.mp hc
    have hg : (1 - w) * ∑ i ∈ Finset.range 99, w ^ i = 1 - w ^ 99 := mul_neg_geom_sum w 99
    have hs : 99 * w ^ 99 ≤ ∑ i ∈ Finset.range 99, w ^ i := by
      have h5 : ∑ i ∈ Finset.range 99, w ^ 99 ≤ ∑ i ∈ Finset.range 99, w ^ i :=
        Finset.sum_le_sum (fun i hi =>
          pow_le_pow_of_le_one h0 h1 (by have := Finset.mem_range.mp hi; omega))
      simpa using h5
    have h5 : (1 - w) * (99 / 8) ≤ 1 - w ^ 99 := by
      rw [← hg]
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have hp : 0 ≤ w * (1 - w) := mul_nonneg h0 (by linarith)
    have hq : w + w ^ 2 ≤ 2 := by nlinarith
    have h6 : w ^ 2 - w ^ 4 = w * (1 - w) * (w + w ^ 2) := by ring
    have h7 : w * (1 - w) * (w + w ^ 2) ≤ w * (1 - w) * 2 :=
      mul_le_mul_of_nonneg_left hq hp
    have h8 : w * ((1 - w) * (99 / 8)) ≤ w * (1 - w ^ 99) :=
      mul_le_mul_of_nonneg_left h5 h0
    rw [h6]
    nlinarith

theorem mo470620_aux_finsum (a : ℕ → ℝ) (ha01 : ∀ n, 0 ≤ a n ∧ a n ≤ 1)
    (hsupp : ∀ n, a n ≠ 0 → ∃ k : ℕ, 2 * 100 ^ k ≤ n ∧ n < 4 * 100 ^ k)
    (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (M : ℕ) :
    (1 - x) * ∑ n ∈ Finset.range M, a n * x ^ n ≤ 9 / 20 := by
  have h1 : ∑ n ∈ Finset.range M, a n * x ^ n ≤
      ∑ k ∈ Finset.range M, ∑ n ∈ Finset.Ico (2 * 100 ^ k) (4 * 100 ^ k), x ^ n := by
    calc ∑ n ∈ Finset.range M, a n * x ^ n
        ≤ ∑ n ∈ Finset.range M, ∑ k ∈ Finset.range M,
            (if 2 * 100 ^ k ≤ n ∧ n < 4 * 100 ^ k then x ^ n else 0) := by
          apply Finset.sum_le_sum
          intro n hn
          have hterm : ∀ k ∈ Finset.range M,
              (0 : ℝ) ≤ (if 2 * 100 ^ k ≤ n ∧ n < 4 * 100 ^ k then x ^ n else 0) := by
            intro k _
            split_ifs
            · positivity
            · exact le_refl 0
          by_cases h0 : a n = 0
          · rw [h0, zero_mul]; exact Finset.sum_nonneg hterm
          · obtain ⟨k, hk1, hk2⟩ := hsupp n h0
            have hkM : k ∈ Finset.range M := by
              rw [Finset.mem_range]
              have h100 : k < 100 ^ k := Nat.lt_pow_self (by norm_num)
              have hnM := Finset.mem_range.mp hn
              omega
            have hle : a n * x ^ n ≤
                (if 2 * 100 ^ k ≤ n ∧ n < 4 * 100 ^ k then x ^ n else 0) := by
              rw [if_pos ⟨hk1, hk2⟩]
              have h2 := (ha01 n).2
              have hxn : 0 ≤ x ^ n := by positivity
              nlinarith
            exact hle.trans (Finset.single_le_sum hterm hkM)
      _ = ∑ k ∈ Finset.range M, ∑ n ∈ Finset.range M,
            (if 2 * 100 ^ k ≤ n ∧ n < 4 * 100 ^ k then x ^ n else 0) := Finset.sum_comm
      _ ≤ ∑ k ∈ Finset.range M, ∑ n ∈ Finset.Ico (2 * 100 ^ k) (4 * 100 ^ k), x ^ n := by
          apply Finset.sum_le_sum
          intro k _
          rw [← Finset.sum_filter]
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro n hn
            rw [Finset.mem_filter] at hn
            exact Finset.mem_Ico.mpr hn.2
          · intro n _ _; positivity
  have hx : 0 ≤ 1 - x := by linarith
  have h2 : (1 - x) * ∑ k ∈ Finset.range M, ∑ n ∈ Finset.Ico (2 * 100 ^ k) (4 * 100 ^ k), x ^ n
      = ∑ k ∈ Finset.range M, (x ^ (2 * 100 ^ k) - x ^ (4 * 100 ^ k)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_comm]
    exact geom_sum_Ico_mul_neg x (by omega)
  have h3 : ∀ k ∈ Finset.range M, x ^ (2 * 100 ^ k) - x ^ (4 * 100 ^ k) ≤
      9 / 20 * (x ^ (100 ^ k) - x ^ (100 ^ (k + 1))) := by
    intro k _
    have hw0 : 0 ≤ x ^ (100 ^ k) := by positivity
    have hw1 : x ^ (100 ^ k) ≤ 1 := pow_le_one₀ hx0.le hx1.le
    have hp := mo470620_aux_poly (x ^ (100 ^ k)) hw0 hw1
    have e2 : x ^ (2 * 100 ^ k) = (x ^ (100 ^ k)) ^ 2 := by rw [← pow_mul, mul_comm]
    have e4 : x ^ (4 * 100 ^ k) = (x ^ (100 ^ k)) ^ 4 := by rw [← pow_mul, mul_comm]
    have e100 : x ^ (100 ^ (k + 1)) = (x ^ (100 ^ k)) ^ 100 := by rw [← pow_mul, pow_succ]
    rw [e2, e4, e100]
    exact hp
  have h4 : ∑ k ∈ Finset.range M, 9 / 20 * (x ^ (100 ^ k) - x ^ (100 ^ (k + 1)))
      = 9 / 20 * (x ^ (100 ^ 0) - x ^ (100 ^ M)) := by
    rw [← Finset.mul_sum, Finset.sum_range_sub' (fun k => x ^ (100 ^ k))]
  have h5 : (0 : ℝ) ≤ x ^ (100 ^ M) := by positivity
  have h6 : x ^ (100 ^ 0) ≤ 1 := pow_le_one₀ hx0.le hx1.le
  calc (1 - x) * ∑ n ∈ Finset.range M, a n * x ^ n
      ≤ (1 - x) * ∑ k ∈ Finset.range M, ∑ n ∈ Finset.Ico (2 * 100 ^ k) (4 * 100 ^ k), x ^ n :=
        mul_le_mul_of_nonneg_left h1 hx
    _ = ∑ k ∈ Finset.range M, (x ^ (2 * 100 ^ k) - x ^ (4 * 100 ^ k)) := h2
    _ ≤ ∑ k ∈ Finset.range M, 9 / 20 * (x ^ (100 ^ k) - x ^ (100 ^ (k + 1))) :=
        Finset.sum_le_sum h3
    _ = 9 / 20 * (x ^ (100 ^ 0) - x ^ (100 ^ M)) := h4
    _ ≤ 9 / 20 := by linarith

theorem mo470620_aux_abel (a : ℕ → ℝ) (ha01 : ∀ n, 0 ≤ a n ∧ a n ≤ 1)
    (hsupp : ∀ n, a n ≠ 0 → ∃ k : ℕ, 2 * 100 ^ k ≤ n ∧ n < 4 * 100 ^ k)
    (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) : abelMean a x ≤ 9 / 20 := by
  unfold abelMean
  have hx : 0 < 1 - x := by linarith
  have key : ∑' n : ℕ, a (n + 1) * x ^ (n + 1) ≤ (9 / 20) / (1 - x) := by
    apply Real.tsum_le_of_sum_range_le
    · intro n; exact mul_nonneg (ha01 _).1 (by positivity)
    · intro M
      rw [le_div_iff₀ hx]
      have h := mo470620_aux_finsum a ha01 hsupp x hx0 hx1 (M + 1)
      rw [Finset.sum_range_succ'] at h
      have h0 : 0 ≤ a 0 * x ^ 0 := mul_nonneg (ha01 0).1 (by positivity)
      have h1 := mul_nonneg hx.le h0
      linarith
  calc (1 - x) * ∑' n : ℕ, a (n + 1) * x ^ (n + 1)
      ≤ (1 - x) * ((9 / 20) / (1 - x)) := mul_le_mul_of_nonneg_left key hx.le
    _ = 9 / 20 := by field_simp

theorem mo470620_aux_cesaro (a : ℕ → ℝ) (ha01 : ∀ n, 0 ≤ a n ∧ a n ≤ 1)
    (hone : ∀ k n, 2 * 100 ^ k ≤ n → n < 4 * 100 ^ k → a n = 1) (m : ℕ) :
    (1 : ℝ) / 2 ≤ cesaroMean a (4 * 100 ^ m - 1) := by
  unfold cesaroMean
  have hpos : 0 < 100 ^ m := by positivity
  have hsub : Finset.Ico (2 * 100 ^ m) (4 * 100 ^ m) ⊆ Finset.Icc 1 (4 * 100 ^ m - 1) := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    rw [Finset.mem_Icc]
    omega
  have h1 : ∑ i ∈ Finset.Ico (2 * 100 ^ m) (4 * 100 ^ m), a i ≤
      ∑ i ∈ Finset.Icc 1 (4 * 100 ^ m - 1), a i :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => (ha01 i).1)
  have h2 : ∑ i ∈ Finset.Ico (2 * 100 ^ m) (4 * 100 ^ m), a i = 2 * 100 ^ m := by
    rw [Finset.sum_congr rfl (fun i hi =>
      hone m i (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2)]
    have hc : 4 * 100 ^ m - 2 * 100 ^ m = 2 * 100 ^ m := by omega
    simp [hc]
  have hcast : ((4 * 100 ^ m - 1 : ℕ) : ℝ) = 4 * 100 ^ m - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have h100 : (1 : ℝ) ≤ 100 ^ m := one_le_pow₀ (by norm_num)
  rw [hcast, le_div_iff₀ (by linarith)]
  linarith

theorem mo470620_aux_cesaro_le (a : ℕ → ℝ) (ha01 : ∀ n, 0 ≤ a n ∧ a n ≤ 1) (n : ℕ) :
    cesaroMean a n ≤ 1 := by
  unfold cesaroMean
  apply div_le_one_of_le₀ _ (Nat.cast_nonneg n)
  have h := Finset.sum_le_card_nsmul (Finset.Icc 1 n) a 1 (fun i _ => (ha01 i).2)
  simpa using h

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_470620.main) := by
  intro h
  have key : ∃ a : ℕ → ℝ, (∀ n, 0 ≤ a n ∧ a n ≤ 1) ∧
      (∀ n, a n ≠ 0 → ∃ k : ℕ, 2 * 100 ^ k ≤ n ∧ n < 4 * 100 ^ k) ∧
      (∀ k n, 2 * 100 ^ k ≤ n → n < 4 * 100 ^ k → a n = 1) := by
    refine ⟨Set.indicator {n | ∃ k : ℕ, 2 * 100 ^ k ≤ n ∧ n < 4 * 100 ^ k} (fun _ => (1 : ℝ)),
      ?_, ?_, ?_⟩
    · intro n
      by_cases hn : n ∈ {n | ∃ k : ℕ, 2 * 100 ^ k ≤ n ∧ n < 4 * 100 ^ k}
      · rw [Set.indicator_of_mem hn]; norm_num
      · rw [Set.indicator_of_notMem hn]; norm_num
    · intro n hn
      by_contra hc
      exact hn (Set.indicator_of_notMem
        (show n ∉ {n | ∃ k : ℕ, 2 * 100 ^ k ≤ n ∧ n < 4 * 100 ^ k} from hc) _)
    · intro k n h1 h2
      exact Set.indicator_of_mem (show n ∈ {n | ∃ k : ℕ, 2 * 100 ^ k ≤ n ∧ n < 4 * 100 ^ k}
        from ⟨k, h1, h2⟩) _
  obtain ⟨a, ha01, hsupp, hone⟩ := key
  obtain ⟨-, -, h3⟩ := h a 1 (fun n _ => ⟨by linarith [(ha01 n).1], (ha01 n).2⟩)
  have hβ : (1 : ℝ) / 2 ≤ limsup (cesaroMean a) atTop := by
    apply le_limsup_of_frequently_le
    · rw [frequently_atTop]
      intro m
      refine ⟨4 * 100 ^ m - 1, ?_, mo470620_aux_cesaro a ha01 hone m⟩
      have h100 : m < 100 ^ m := Nat.lt_pow_self (by norm_num)
      show m ≤ 4 * 100 ^ m - 1
      omega
    · exact isBoundedUnder_of ⟨1, fun n => mo470620_aux_cesaro_le a ha01 n⟩
  have hb : limsup (abelMean a) (nhdsWithin 1 (Set.Iio 1)) ≤ 9 / 20 := by
    apply limsup_le_of_le
    · apply IsBoundedUnder.isCoboundedUnder_le
      refine ⟨0, ?_⟩
      rw [eventually_map]
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with x hx
      exact mul_nonneg (by linarith [hx.2])
        (tsum_nonneg (fun n => mul_nonneg (ha01 _).1 (pow_nonneg hx.1.le _)))
    · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with x hx
      exact mo470620_aux_abel a ha01 hsupp x hx.1 hx.2
  linarith
