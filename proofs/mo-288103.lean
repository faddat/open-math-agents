import OMAStatements.S_mo_288103
import Mathlib

open scoped RealInnerProductSpace
open OMA.S_mo_288103

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_288103.main) := by
  intro hmain
  let g : E 3 ≃ₗᵢ[ℝ] E 3 :=
    { toFun := fun v => WithLp.toLp 2 ![v 1, v 2, v 3, -v 0]
      invFun := fun v => WithLp.toLp 2 ![-v 3, v 0, v 1, v 2]
      map_add' := by
        intro a b; ext i; fin_cases i <;> simp <;> ring
      map_smul' := by
        intro c a; ext i; fin_cases i <;> simp
      left_inv := by
        intro v; ext i; fin_cases i <;> simp
      right_inv := by
        intro v; ext i; fin_cases i <;> simp
      norm_map' := by
        intro v
        simp only [EuclideanSpace.norm_eq, Fin.sum_univ_four]
        congr 1
        simp [Fin.sum_univ_four]; ring }
  have hg : ∀ v : E 3, g v = WithLp.toLp 2 ![v 1, v 2, v 3, -v 0] := fun v => rfl
  have hg4 : ∀ v : E 3, (g ^ 4) v = -v := by
    intro v
    simp only [pow_succ, pow_zero, one_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply, hg]
    ext i; fin_cases i <;> simp
  have hg8 : g ^ 8 = 1 := by
    ext v
    rw [show (8 : ℕ) = 4 + 4 by rfl, pow_add, LinearIsometryEquiv.coe_mul, Function.comp_apply,
      hg4, hg4, neg_neg]
    rfl
  have hrep : ∀ h ∈ Subgroup.zpowers g, ∃ a : ℕ, a < 8 ∧ h = g ^ a := by
    intro h hh
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hh
    have h8 : g ^ (8 : ℤ) = 1 := by rw [zpow_ofNat]; exact hg8
    rw [zpow_eq_zpow_emod k h8]
    refine ⟨(k % 8).toNat, by omega, ?_⟩
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
  have hpowfix : ∀ (h : E 3 ≃ₗᵢ[ℝ] E 3) (p : E 3), h p = p → ∀ m : ℕ, (h ^ m) p = p := by
    intro h p hp m
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ, LinearIsometryEquiv.coe_mul, Function.comp_apply, hp, ih]
  have hg4k : ∀ j : ℕ, g ^ (4 + 8 * j) = g ^ 4 := by
    intro j; rw [pow_add, pow_mul, hg8, one_pow, mul_one]
  have hfree : ∀ h ∈ Subgroup.zpowers g, ∀ p ∈ Metric.sphere (0 : E 3) 1, h p = p → h = 1 := by
    intro h hh p hp hfix
    obtain ⟨a, ha, rfl⟩ := hrep h hh
    have hp0 : p ≠ 0 := by
      intro h0; rw [h0] at hp; simp at hp
    have key : ∀ m j : ℕ, a * m = 4 + 8 * j → False := by
      intro m j hm
      have := hpowfix _ p hfix m
      rw [← pow_mul, hm, hg4k, hg4] at this
      apply hp0
      have h2 : (2 : ℝ) • p = 0 := by rw [two_smul]; nth_rewrite 1 [← this]; simp
      exact (smul_eq_zero.1 h2).resolve_left (by norm_num)
    interval_cases a
    · rfl
    · exact (key 4 0 rfl).elim
    · exact (key 2 0 rfl).elim
    · exact (key 4 1 rfl).elim
    · exact (key 1 0 rfl).elim
    · exact (key 4 2 rfl).elim
    · exact (key 2 1 rfl).elim
    · exact (key 4 3 rfl).elim
  have hne1 : g ≠ 1 := by
    intro h1
    have := congrArg (fun f : E 3 ≃ₗᵢ[ℝ] E 3 => (f (WithLp.toLp 2 ![1, 0, 0, 0]) : E 3) 0) h1
    simp [hg] at this
  let e0 : E 3 := WithLp.toLp 2 ![1, 0, 0, 0]
  let q : E 3 := WithLp.toLp 2 ![3 / 5, 4 / 5, 0, 0]
  have he0 : e0 ∈ Metric.sphere (0 : E 3) 1 := by
    simp [e0, EuclideanSpace.norm_eq, Fin.sum_univ_four]
  have hq : q ∈ Metric.sphere (0 : E 3) 1 := by
    simp only [mem_sphere_iff_norm, sub_zero, q, EuclideanSpace.norm_eq, Fin.sum_univ_four]
    rw [Real.sqrt_eq_one]
    simp [Fin.sum_univ_four]; norm_num
  have hfin : (Subgroup.zpowers g : Set (E 3 ≃ₗᵢ[ℝ] E 3)).Finite := by
    apply (Set.finite_range (fun a : Fin 8 => g ^ (a : ℕ))).subset
    intro h hh
    obtain ⟨a, ha, rfl⟩ := hrep h hh
    exact ⟨⟨a, ha⟩, rfl⟩
  have hbot : Subgroup.zpowers g ≠ ⊥ := by
    intro hb
    apply hne1
    have : g ∈ Subgroup.zpowers g := Subgroup.mem_zpowers g
    rw [hb] at this
    exact (Subgroup.mem_bot).1 this
  have heq := hmain 3 (by norm_num) (Subgroup.zpowers g) hbot hfin hfree e0 he0 q hq
  -- r at q is small
  have hrq : r (Subgroup.zpowers g) q ≤ Real.arccos (12 / 25) := by
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro d ⟨h, -, -, rfl⟩
      exact Real.arccos_nonneg _
    · refine ⟨g, Subgroup.mem_zpowers g, hne1, ?_⟩
      congr 1
      simp [q, hg, PiLp.inner_apply, Fin.sum_univ_four]
      norm_num
  -- r at e0 is large
  have hre : Real.arccos 0 ≤ r (Subgroup.zpowers g) e0 := by
    apply le_csInf
    · exact ⟨_, g, Subgroup.mem_zpowers g, hne1, rfl⟩
    · rintro d ⟨h, hh, hne, rfl⟩
      obtain ⟨a, ha, rfl⟩ := hrep h hh
      have hval : ⟪e0, (g ^ a) e0⟫ = 0 ∨ ⟪e0, (g ^ a) e0⟫ = -1 := by
        interval_cases a
        · exact absurd (pow_zero g) hne
        all_goals
          simp [e0, pow_succ, LinearIsometryEquiv.coe_mul, hg, PiLp.inner_apply,
            Fin.sum_univ_four]
      rcases hval with h0 | h1
      · rw [h0]
      · rw [h1, Real.arccos_neg_one, Real.arccos_zero]; linarith [Real.pi_pos]
  have hlt : Real.arccos (12 / 25) < Real.arccos 0 :=
    Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)
  linarith
