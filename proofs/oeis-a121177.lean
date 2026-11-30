import OMAStatements.S_oeis_a121177

-- Credit: @faddat

theorem OMA.solution : type_of% @OMA.S_oeis_a121177.main := by
  intro n _
  have h1 : (2 * n) / 2 = n := by omega
  have h2 : ((-1 : ℚ)) ^ (2 * n) = 1 := by
    rw [pow_mul]; norm_num
  have h3 : (5 : ℚ) ^ ((n : ℤ) - 1) = (5 : ℚ) ^ n / 5 := by
    rw [zpow_sub_one₀ (by norm_num : (5 : ℚ) ≠ 0), zpow_natCast]; rfl
  unfold OMA.S_oeis_a121177.a OMA.S_oeis_a121177.m
  rw [h1, h2, h3]
  ring
