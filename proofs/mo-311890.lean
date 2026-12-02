import OMAStatements.S_mo_311890
import Mathlib
open Filter Topology
open OMA.S_mo_311890

namespace OMAH311890

theorem hQ (x : ℝ) : HasDerivAt Q (-(Real.sinh x) / Real.cosh x ^ 2) x := by
  have h := (Real.hasDerivAt_cosh x).inv (Real.cosh_pos x).ne'
  unfold Q
  exact h

theorem dQ : deriv Q = fun x => -(Real.sinh x) / Real.cosh x ^ 2 := by
  funext x; exact (hQ x).deriv

theorem hQ2 (x : ℝ) : HasDerivAt (fun x => -(Real.sinh x) / Real.cosh x ^ 2)
    ((-(Real.cosh x) * Real.cosh x ^ 2 + Real.sinh x * (2 * Real.cosh x * Real.sinh x)) / (Real.cosh x ^ 2) ^ 2) x := by
  have h1 := (Real.hasDerivAt_sinh x).neg
  have h2 := (Real.hasDerivAt_cosh x).pow 2
  have h := h1.div h2 (pow_ne_zero 2 (Real.cosh_pos x).ne')
  exact h.congr_deriv (by first | ring1 | simp | (simp; ring1))

end OMAH311890

open OMAH311890 in
theorem OMA.solution : type_of% @OMA.S_mo_311890.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Real.contDiff_cosh.inv (fun x => (Real.cosh_pos x).ne')
  · intro x
    rw [dQ, (hQ2 x).deriv]
    have hc := (Real.cosh_pos x).ne'
    have e := Real.cosh_sq_sub_sinh_sq x
    unfold Q
    field_simp
    nlinarith [e]
  · rw [dQ]; simp
  · intro x; exact inv_pos.mpr (Real.cosh_pos x)
  · have : Tendsto Real.cosh atTop atTop := by
      refine tendsto_atTop_mono (fun x => ?_) (Real.tendsto_exp_atTop.atTop_div_const (by norm_num : (0:ℝ) < 2))
      rw [Real.cosh_eq]; linarith [Real.exp_pos (-x)]
    exact tendsto_inv_atTop_zero.comp this
