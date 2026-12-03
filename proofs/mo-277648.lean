import OMAStatements.S_mo_277648
import Mathlib

namespace OMA.X277648
open OMA.S_mo_277648 Matrix

theorem nc (a b : Vec) : (-a) ⨯₃ b = -(a ⨯₃ b) := by
  rw [map_neg, LinearMap.neg_apply]

theorem cn (a b : Vec) : a ⨯₃ (-b) = -(a ⨯₃ b) := by
  rw [map_neg]

theorem negMem (w : Triple) (x : Vec) (h : x ∈ signed w) : -x ∈ signed w := by
  rcases h with rfl | ⟨i, rfl | rfl⟩
  · left; simp
  · right; exact ⟨i, Or.inr rfl⟩
  · right; exact ⟨i, Or.inl (neg_neg _)⟩

theorem pairMem (v : Triple) (i j : Fin 3) : v i ⨯₃ v j ∈ signed (crosses v) := by
  fin_cases i <;> fin_cases j
  · left; exact cross_self _
  · right; exact ⟨2, Or.inl rfl⟩
  · right; exact ⟨1, Or.inr (cross_anticomm _ _).symm⟩
  · right; exact ⟨2, Or.inr (cross_anticomm _ _).symm⟩
  · left; exact cross_self _
  · right; exact ⟨0, Or.inl rfl⟩
  · right; exact ⟨1, Or.inl rfl⟩
  · right; exact ⟨0, Or.inr (cross_anticomm _ _).symm⟩
  · left; exact cross_self _

theorem p1a (v : Triple) :
    {z | ∃ a ∈ Set.range v, ∃ b ∈ Set.range v, a ⨯₃ b = z} = signed (crosses v) := by
  ext z
  constructor
  · rintro ⟨a, ⟨i, rfl⟩, b, ⟨j, rfl⟩, rfl⟩
    exact pairMem v i j
  · rintro (rfl | ⟨i, rfl | rfl⟩)
    · exact ⟨v 0, ⟨0, rfl⟩, v 0, ⟨0, rfl⟩, cross_self _⟩
    · fin_cases i
      · exact ⟨v 1, ⟨1, rfl⟩, v 2, ⟨2, rfl⟩, rfl⟩
      · exact ⟨v 2, ⟨2, rfl⟩, v 0, ⟨0, rfl⟩, rfl⟩
      · exact ⟨v 0, ⟨0, rfl⟩, v 1, ⟨1, rfl⟩, rfl⟩
    · fin_cases i
      · exact ⟨v 2, ⟨2, rfl⟩, v 1, ⟨1, rfl⟩, (cross_anticomm _ _).symm⟩
      · exact ⟨v 0, ⟨0, rfl⟩, v 2, ⟨2, rfl⟩, (cross_anticomm _ _).symm⟩
      · exact ⟨v 1, ⟨1, rfl⟩, v 0, ⟨0, rfl⟩, (cross_anticomm _ _).symm⟩

theorem p1b (v : Triple) :
    {z | ∃ a ∈ signed v, ∃ b ∈ signed v, a ⨯₃ b = z} = signed (crosses v) := by
  apply Set.Subset.antisymm
  · rintro z ⟨a, ha, b, hb, rfl⟩
    rcases ha with rfl | ⟨i, rfl | rfl⟩ <;> rcases hb with rfl | ⟨j, rfl | rfl⟩
    all_goals first
      | (left; simp; done)
      | exact pairMem v i j
      | (rw [cn]; exact negMem _ _ (pairMem v i j))
      | (rw [nc]; exact negMem _ _ (pairMem v i j))
      | (rw [nc, cn, neg_neg]; exact pairMem v i j)
  · rw [← p1a]
    rintro z ⟨a, ⟨i, rfl⟩, b, ⟨j, rfl⟩, rfl⟩
    exact ⟨v i, Or.inr ⟨i, Or.inl rfl⟩, v j, Or.inr ⟨j, Or.inl rfl⟩, rfl⟩

theorem radSmul (t : ℝ) (w : Triple) : radius (t • w) = |t| * radius w := by
  simp only [OMA.S_mo_277648.radius, Pi.smul_apply, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]
  rw [mul_max_of_nonneg _ _ (abs_nonneg t), mul_max_of_nonneg _ _ (abs_nonneg t)]

theorem crossSmul (t : ℝ) (w : Triple) : crosses (t • w) = (t ^ 2) • crosses w := by
  ext i : 1
  fin_cases i <;>
    simp [OMA.S_mo_277648.crosses, LinearMap.map_smul₂, map_smul, smul_smul, pow_two]

theorem normSmul (s : ℝ) (hs : 0 < s) (u : Triple) : normalize (s • u) = normalize u := by
  simp only [OMA.S_mo_277648.normalize, radSmul, abs_of_pos hs, smul_smul]
  congr 1
  rw [_root_.mul_inv_rev, mul_assoc, inv_mul_cancel₀ hs.ne', mul_one]

theorem stepSmul (t : ℝ) (ht : t ≠ 0) (w : Triple) : step (t • w) = step w := by
  simp only [OMA.S_mo_277648.step]
  rw [crossSmul]
  exact normSmul _ (by positivity) _

theorem radZero (w : Triple) (h : radius w = 0) : w = 0 := by
  have h0 := norm_nonneg (WithLp.toLp 2 (w 0))
  have h1 := norm_nonneg (WithLp.toLp 2 (w 1))
  have h2 := norm_nonneg (WithLp.toLp 2 (w 2))
  have a0 : ‖WithLp.toLp 2 (w 0)‖ ≤ radius w := le_max_left _ _
  have a1 : ‖WithLp.toLp 2 (w 1)‖ ≤ radius w := le_trans (le_max_left _ _) (le_max_right _ _)
  have a2 : ‖WithLp.toLp 2 (w 2)‖ ≤ radius w := le_trans (le_max_right _ _) (le_max_right _ _)
  have z : ∀ i : Fin 3, ‖WithLp.toLp 2 (w i)‖ = 0 := by
    intro i; fin_cases i
    · exact le_antisymm (h ▸ a0) h0
    · exact le_antisymm (h ▸ a1) h1
    · exact le_antisymm (h ▸ a2) h2
  funext i
  have := z i
  rw [norm_eq_zero] at this
  have := congrArg (WithLp.ofLp) this
  simpa using this

theorem stepNorm (w : Triple) : step (normalize w) = step w := by
  by_cases hr : radius w = 0
  · have hw := radZero w hr
    simp [OMA.S_mo_277648.normalize, hw]
  · exact stepSmul _ (inv_ne_zero hr) w

theorem cc (v : Triple) : crosses (crosses v) = (v 0 ⬝ᵥ (v 1 ⨯₃ v 2)) • v := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [OMA.S_mo_277648.crosses, cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

end OMA.X277648

open OMA.S_mo_277648 OMA.X277648 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_277648.main := by
  refine ⟨fun v => ⟨p1a v, p1b v⟩, ?_⟩
  intro v hv
  have e2 : step (step v) = normalize ((v 0 ⬝ᵥ (v 1 ⨯₃ v 2)) • v) := by
    conv_lhs => rw [show step v = normalize (crosses v) from rfl, stepNorm]
    show normalize (crosses (crosses v)) = _
    rw [cc]
  rw [e2, stepNorm, stepSmul _ hv]
