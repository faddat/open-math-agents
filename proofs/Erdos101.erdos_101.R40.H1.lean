import OMAReductions.R_Erdos101_erdos_101_R40

namespace R40H1Aux

open EuclideanGeometry

lemma coord_of_mem {p q r : ℝ²} (hr : r ∈ line[ℝ, p, q]) :
    (q 1 - p 1) * (r 0 - p 0) - (q 0 - p 0) * (r 1 - p 1) = 0 := by
  have hmem : r -ᵥ p ∈ (line[ℝ, p, q]).direction :=
    AffineSubspace.vsub_mem_direction hr (left_mem_affineSpan_pair ℝ p q)
  rw [direction_affineSpan, vectorSpan_pair] at hmem
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hmem
  rw [vsub_eq_sub, vsub_eq_sub] at hs
  have h0 := congrArg (fun v : ℝ² => v 0) hs
  have h1 := congrArg (fun v : ℝ² => v 1) hs
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at h0 h1
  rw [← h0, ← h1]; ring

lemma mem_of_coord {p q r : ℝ²} (hpq : p ≠ q)
    (h : (q 1 - p 1) * (r 0 - p 0) - (q 0 - p 0) * (r 1 - p 1) = 0) :
    r ∈ line[ℝ, p, q] := by
  have key : ∃ t : ℝ, r 0 = p 0 + t * (q 0 - p 0) ∧ r 1 = p 1 + t * (q 1 - p 1) := by
    by_cases h0 : q 0 - p 0 = 0
    · have h1 : q 1 - p 1 ≠ 0 := by
        intro h1
        apply hpq
        ext i; fin_cases i
        · simp; linarith
        · simp; linarith
      refine ⟨(r 1 - p 1) / (q 1 - p 1), ?_, ?_⟩
      · rw [h0] at h
        have : r 0 - p 0 = 0 := by
          rcases mul_eq_zero.mp (by linarith : (q 1 - p 1) * (r 0 - p 0) = 0) with h2 | h2
          · exact absurd h2 h1
          · exact h2
        rw [h0]; linarith
      · field_simp; ring
    · refine ⟨(r 0 - p 0) / (q 0 - p 0), ?_, ?_⟩
      · field_simp; ring
      · field_simp; linear_combination -h
  obtain ⟨t, h0, h1⟩ := key
  have e : r = AffineMap.lineMap p q t := by
    rw [AffineMap.lineMap_apply_module]
    ext i; fin_cases i
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; simp; rw [h0]; ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; simp; rw [h1]; ring
  rw [e]
  exact AffineMap.lineMap_mem_affineSpan_pair t p q

open Classical in
noncomputable def P1 (L : AffineSubspace ℝ ℝ²) : ℝ² × ℝ² :=
  if h : ∃ pq : ℝ² × ℝ², pq.1 ≠ pq.2 ∧ L = line[ℝ, pq.1, pq.2] then h.choose else (0, 0)

noncomputable def A (L : AffineSubspace ℝ ℝ²) : ℝ := (P1 L).2 1 - (P1 L).1 1
noncomputable def Bc (L : AffineSubspace ℝ ℝ²) : ℝ := -((P1 L).2 0 - (P1 L).1 0)
noncomputable def C (L : AffineSubspace ℝ ℝ²) : ℝ := -(A L * (P1 L).1 0 + Bc L * (P1 L).1 1)

lemma eqn (L : AffineSubspace ℝ ℝ²) (hL : ∃ p q : ℝ², p ≠ q ∧ L = line[ℝ, p, q]) :
    0 < (A L) ^ 2 + (Bc L) ^ 2 ∧ ∀ x : ℝ², x ∈ L ↔ A L * x 0 + Bc L * x 1 + C L = 0 := by
  have h : ∃ pq : ℝ² × ℝ², pq.1 ≠ pq.2 ∧ L = line[ℝ, pq.1, pq.2] := by
    obtain ⟨p, q, hpq, e⟩ := hL; exact ⟨(p, q), hpq, e⟩
  have hP : P1 L = h.choose := by simp [P1, h]
  obtain ⟨hne, hLe⟩ := h.choose_spec
  set p := h.choose.1
  set q := h.choose.2
  have hA : A L = q 1 - p 1 := by simp [A, hP, p, q]
  have hB : Bc L = -(q 0 - p 0) := by simp [Bc, hP, p, q]
  have hC : C L = -(A L * p 0 + Bc L * p 1) := by simp [C, hP, p, q]
  constructor
  · rw [hA, hB]
    by_contra hc
    apply hne
    have e1 : q 1 - p 1 = 0 := by nlinarith [sq_nonneg (q 1 - p 1), sq_nonneg (q 0 - p 0)]
    have e0 : q 0 - p 0 = 0 := by nlinarith [sq_nonneg (q 1 - p 1), sq_nonneg (q 0 - p 0)]
    ext i; fin_cases i
    · simp; linarith
    · simp; linarith
  · intro x
    rw [hC, hA, hB]; rw [hLe]
    constructor
    · intro hx; have := coord_of_mem hx; linear_combination this
    · intro hx; exact mem_of_coord hne (by linear_combination hx)

lemma par (a1 b1 c1 a2 b2 c2 x0 x1 y0 y1 : ℝ) (h1 : 0 < a1 ^ 2 + b1 ^ 2)
    (hΔ : a1 * b2 - a2 * b1 = 0) (hx1 : a1 * x0 + b1 * x1 + c1 = 0)
    (hx2 : a2 * x0 + b2 * x1 + c2 = 0) (hy : a1 * y0 + b1 * y1 + c1 = 0) :
    a2 * y0 + b2 * y1 + c2 = 0 := by
  have k : (a1 ^ 2 + b1 ^ 2) * (a2 * y0 + b2 * y1 + c2) = 0 := by
    linear_combination (a1 ^ 2 + b1 ^ 2) * hx2 + (a1 * a2 + b1 * b2) * (hy - hx1) +
      (a1 * (y1 - x1) - b1 * (y0 - x0)) * hΔ
  rcases mul_eq_zero.mp k with h | h
  · linarith
  · exact h

end R40H1Aux

open R40H1Aux EuclideanGeometry in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R40.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R40.H1
  intro S B hB
  have E : ∀ L ∈ B, 0 < (A L) ^ 2 + (Bc L) ^ 2 ∧
      ∀ x : ℝ², x ∈ L ↔ A L * x 0 + Bc L * x 1 + C L = 0 := by
    intro L hL
    apply eqn
    obtain ⟨⟨p, -, q, -, hpq, e⟩, -⟩ := hB L hL
    exact ⟨p, q, hpq, e.symm⟩
  refine ⟨A, Bc, C, E, ?_, ?_⟩
  · intro L₁ h₁ L₂ h₂ hne hΔ x ⟨hx1, hx2⟩
    apply hne
    rw [(E L₁ h₁).2] at hx1
    rw [(E L₂ h₂).2] at hx2
    ext y
    rw [(E L₁ h₁).2, (E L₂ h₂).2]
    constructor
    · intro hy
      exact par _ _ _ _ _ _ _ _ _ _ (E L₁ h₁).1 hΔ hx1 hx2 hy
    · intro hy
      have hΔ' : A L₂ * Bc L₁ - A L₁ * Bc L₂ = 0 := by linarith
      exact par _ _ _ _ _ _ _ _ _ _ (E L₂ h₂).1 hΔ' hx2 hx1 hy
  · intro L₁ h₁ L₂ h₂ hΔ
    set a1 := A L₁; set b1 := Bc L₁; set c1 := C L₁
    set a2 := A L₂; set b2 := Bc L₂; set c2 := C L₂
    set Δ := a1 * b2 - a2 * b1 with hΔdef
    let p : ℝ² := !₂[(b1 * c2 - b2 * c1) / Δ, (c1 * a2 - c2 * a1) / Δ]
    have p0 : p 0 = (b1 * c2 - b2 * c1) / Δ := by simp [p]
    have p1 : p 1 = (c1 * a2 - c2 * a1) / Δ := by simp [p]
    refine ⟨p, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [(E L₁ h₁).2, p0, p1]; field_simp; ring
    · rw [(E L₂ h₂).2, p0, p1]; field_simp; ring
    · intro q hq1 hq2
      rw [(E L₁ h₁).2] at hq1
      rw [(E L₂ h₂).2] at hq2
      ext i; fin_cases i
      · show q 0 = p 0
        rw [p0, eq_div_iff hΔ]; linear_combination b2 * hq1 - b1 * hq2
      · show q 1 = p 1
        rw [p1, eq_div_iff hΔ]; linear_combination a1 * hq2 - a2 * hq1
    · rw [p0]; field_simp
    · rw [p1]; field_simp
    · intro L₃ h₃
      rw [(E L₃ h₃).2, p0, p1]
      have : A L₃ * ((b1 * c2 - b2 * c1) / Δ) + Bc L₃ * ((c1 * a2 - c2 * a1) / Δ) + C L₃ =
          (a1 * (b2 * C L₃ - Bc L₃ * c2) - b1 * (a2 * C L₃ - A L₃ * c2) +
            c1 * (a2 * Bc L₃ - A L₃ * b2)) / Δ := by
        field_simp; ring
      rw [this, div_eq_zero_iff]
      simp [hΔ]
