import OMAStatements.S_mo_420260

theorem no_crit_420260 (x : ℝ) : ¬ HasDerivAt (fun x : ℝ => abs (abs x - 1)) 0 x := by
  intro h
  have hw := h.hasDerivWithinAt (s := Set.Ioi x)
  obtain ⟨s, c, r, hr, hs, hlin⟩ : ∃ s c r : ℝ, 0 < r ∧ s ≠ 0 ∧
      ∀ y, x ≤ y → y < x + r → abs (abs y - 1) = s * y + c := by
    rcases lt_or_ge x (-1) with h1 | h1
    · refine ⟨-1, -1, -1 - x, by linarith, by norm_num, fun y hy1 hy2 => ?_⟩
      rw [abs_of_neg (by linarith : y < 0), abs_of_nonneg (by linarith)]; ring
    rcases lt_or_ge x 0 with h2 | h2
    · refine ⟨1, 1, -x, by linarith, by norm_num, fun y hy1 hy2 => ?_⟩
      rw [abs_of_neg (by linarith : y < 0), abs_of_nonpos (by linarith)]; ring
    rcases lt_or_ge x 1 with h3 | h3
    · refine ⟨-1, 1, 1 - x, by linarith, by norm_num, fun y hy1 hy2 => ?_⟩
      rw [abs_of_nonneg (by linarith : 0 ≤ y), abs_of_nonpos (by linarith)]; ring
    · refine ⟨1, -1, 1, by linarith, by norm_num, fun y hy1 hy2 => ?_⟩
      rw [abs_of_nonneg (by linarith : 0 ≤ y), abs_of_nonneg (by linarith)]; ring
  have hlin' : HasDerivWithinAt (fun y : ℝ => s * y + c) s (Set.Ioi x) x := by
    have := (((hasDerivAt_id x).const_mul s).add_const c).hasDerivWithinAt (s := Set.Ioi x)
    simpa using this
  have heq : HasDerivWithinAt (fun y : ℝ => abs (abs y - 1)) s (Set.Ioi x) x := by
    refine hlin'.congr_of_eventuallyEq ?_ (hlin x le_rfl (by linarith))
    filter_upwards [Ioo_mem_nhdsGT (show x < x + r by linarith)] with y hy
    exact hlin y hy.1.le hy.2
  have := (uniqueDiffWithinAt_Ioi x).eq_deriv _ hw heq
  exact hs this.symm

open OMA.S_mo_420260 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_420260.main) := by
  intro H
  have hf : Continuous (fun x : ℝ => abs (abs x - 1)) := by fun_prop
  have hpeak : StrictPeak (fun x : ℝ => abs (abs x - 1)) 0 := by
    refine ⟨1, one_pos, fun x h1 h2 => ?_⟩
    simp only [sub_zero] at h1 h2
    simp only [abs_zero, zero_sub, abs_neg, abs_one]
    rw [abs_of_neg (by linarith)]; linarith
  have hval : StrictPeak (fun t : ℝ => - abs (abs t - 1)) 1 := by
    refine ⟨1, one_pos, fun x h1 h2 => ?_⟩
    have hx := abs_lt.mp h2
    simp only [abs_one, sub_self, abs_zero, neg_zero]
    rw [abs_of_pos (by linarith : (0:ℝ) < x)]
    linarith [h1]
  obtain ⟨η, hη, hη2⟩ := H (fun x : ℝ => abs (abs x - 1)) 0 1 (fun _ _ => 0) hf hpeak hval
    (fun _ => continuous_const)
    (fun d hd => ⟨1, one_pos, fun e _ _ p => by simpa using hd⟩) 1 one_pos
  obtain ⟨p, -, hd, -, -⟩ := hη2 (η / 2) (by rw [abs_of_pos (by linarith)]; linarith)
    (by rw [abs_of_pos (by linarith)]; linarith)
  have hc : HasDerivAt (fun x : ℝ => ((x, p.2) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have hd' : HasFDerivAt (𝕜 := ℝ) (Perturbed (fun x : ℝ => abs (abs x - 1)) (fun _ _ => 0) (η / 2)) 0
      ((p.1, p.2) : ℝ × ℝ) := hd
  have h1 := hd'.comp_hasDerivAt p.1 hc
  have h2 : HasDerivAt (fun x : ℝ => abs (abs x - 1)) 0 p.1 := by
    have h3 := h1.sub_const (abs (abs p.2 - 1))
    simpa [Perturbed, Function.comp_def] using h3
  exact no_crit_420260 p.1 h2
