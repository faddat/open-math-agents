import OMAStatements.S_mo_449579

theorem OMA.solution : type_of% @OMA.S_mo_449579.main := by
  intro V _ G p hp hcf
  classical
  obtain ⟨H, _, maxH⟩ := SimpleGraph.exists_isTuranMaximal (V := V) hp
  have h1 : G.edgeFinset.card ≤ H.edgeFinset.card := maxH.2 hcf
  have h2 : H.edgeFinset.card = (SimpleGraph.turanGraph (Fintype.card V) p).edgeFinset.card :=
    ((SimpleGraph.isTuranMaximal_iff_nonempty_iso_turanGraph hp).mp maxH).some.card_edgeFinset_eq
  have h3 := SimpleGraph.mul_card_edgeFinset_turanGraph_le (n := Fintype.card V) (r := p)
  have hn : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
  have h5 : ((2 * p * G.edgeFinset.card : ℕ) : ℝ) ≤ (((p - 1) * Fintype.card V ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_le_mul_left (2 * p) (h1.trans h2.le)).trans h3
  push_cast [Nat.cast_sub (show 1 ≤ p from hp)] at h5
  rw [hn]
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  rw [show (1 - 1 / (p : ℝ)) * (Fintype.card V : ℝ) ^ 2 / 2 =
      ((p : ℝ) - 1) * (Fintype.card V : ℝ) ^ 2 / (2 * p) by field_simp]
  rw [le_div_iff₀ (by positivity)]
  linarith
