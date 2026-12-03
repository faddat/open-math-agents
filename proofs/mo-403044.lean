import OMAStatements.S_mo_403044
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_403044.main := by
  intro V
  refine ⟨fun v hv => ⟨(v.1, v.2.1), ?_, ?_⟩, fun v hv hne l hl => ?_⟩
  · have hv' : v.1 + v.2.1 + v.2.2 = 0 := hv
    obtain ⟨x, y, z⟩ := v
    simp only [Prod.mk.injEq, true_and]
    simp only at hv'
    linarith
  · rintro ⟨a, b⟩ h
    rw [h]
  · have hv' : v.1 + v.2.1 + v.2.2 = 0 := hv
    obtain ⟨x, y, z⟩ := v
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at hl hv'
    obtain ⟨h1, h2, h3⟩ := hl
    apply hne
    have hx : x = l ^ 3 * x := by
      calc x = l * y := h2
        _ = l * (l * z) := by rw [h3]
        _ = l * (l * (l * x)) := by rw [h1]
        _ = l ^ 3 * x := by ring
    have hq : 0 < l ^ 2 + l + 1 := by nlinarith [sq_nonneg (l + 1 / 2)]
    have hx0 : (l - 1) * x = 0 := by
      have : (l - 1) * (l ^ 2 + l + 1) * x = 0 := by linear_combination -hx
      have h' : (l ^ 2 + l + 1) * ((l - 1) * x) = 0 := by linear_combination this
      rcases mul_eq_zero.mp h' with h | h
      · linarith
      · exact h
    rcases mul_eq_zero.mp hx0 with hl1 | hx00
    · have hl1' : l = 1 := by linarith
      subst hl1'
      have : x = 0 := by linarith
      simp only [Prod.mk_eq_zero]
      refine ⟨this, ?_, ?_⟩ <;> linarith
    · have hy : y = 0 := by
        rw [hx00] at h1
        have hz : z = 0 := by linarith
        rw [hz] at h3
        linarith
      have hz : z = 0 := by linarith
      simp only [Prod.mk_eq_zero]
      exact ⟨hx00, hy, hz⟩
