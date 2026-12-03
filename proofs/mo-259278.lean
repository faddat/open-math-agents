import OMAStatements.S_mo_259278
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_259278.main := by
  intro q h₀ h₁
  set c := q / Real.exp q with hc
  have hcpos : 0 < c := div_pos h₀ (Real.exp_pos q)
  have hce : c * Real.exp q = q := by rw [hc, div_mul_cancel₀ _ (Real.exp_pos q).ne']
  have hstep : ∀ n, OMA.S_mo_259278.tower q (n + 1) = Real.exp (c * OMA.S_mo_259278.tower q n) := by
    intro n
    show Real.exp (q / Real.exp q) ^ OMA.S_mo_259278.tower q n = _
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  have h0 : OMA.S_mo_259278.tower q 0 = 1 := rfl
  have hlt : ∀ n, OMA.S_mo_259278.tower q n < Real.exp q := by
    intro n
    induction n with
    | zero => rw [h0]; exact Real.one_lt_exp_iff.mpr h₀
    | succ n ih =>
      rw [hstep]
      calc Real.exp (c * OMA.S_mo_259278.tower q n) < Real.exp (c * Real.exp q) :=
            Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left ih hcpos)
        _ = Real.exp q := by rw [hce]
  have hmono : StrictMono (OMA.S_mo_259278.tower q) := by
    apply strictMono_nat_of_lt_succ
    intro n
    induction n with
    | zero =>
      rw [hstep, h0, mul_one]
      exact Real.one_lt_exp_iff.mpr hcpos
    | succ n ih =>
      calc OMA.S_mo_259278.tower q (n + 1) = Real.exp (c * OMA.S_mo_259278.tower q n) := hstep n
        _ < Real.exp (c * OMA.S_mo_259278.tower q (n + 1)) :=
            Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left ih hcpos)
        _ = OMA.S_mo_259278.tower q (n + 1 + 1) := (hstep (n + 1)).symm
  have hcontr : ∀ n, Real.exp q - OMA.S_mo_259278.tower q (n + 1) ≤
      q * (Real.exp q - OMA.S_mo_259278.tower q n) := by
    intro n
    rw [hstep]
    set t := OMA.S_mo_259278.tower q n
    have h1 : Real.exp (c * t) = Real.exp q * Real.exp (-(c * (Real.exp q - t))) := by
      rw [← Real.exp_add]
      congr 1
      linear_combination hce
    have h2 := Real.add_one_le_exp (-(c * (Real.exp q - t)))
    have hE := Real.exp_pos q
    rw [h1]
    have h3 := mul_le_mul_of_nonneg_left h2 hE.le
    have h4 : Real.exp q * (c * (Real.exp q - t)) = q * (Real.exp q - t) := by linear_combination (Real.exp q - t) * hce
    linarith
  have hbound : ∀ n, Real.exp q - OMA.S_mo_259278.tower q n ≤ q ^ n * (Real.exp q - 1) := by
    intro n
    induction n with
    | zero => rw [h0]; simp
    | succ n ih =>
      calc Real.exp q - OMA.S_mo_259278.tower q (n + 1)
          ≤ q * (Real.exp q - OMA.S_mo_259278.tower q n) := hcontr n
        _ ≤ q * (q ^ n * (Real.exp q - 1)) := mul_le_mul_of_nonneg_left ih h₀.le
        _ = q ^ (n + 1) * (Real.exp q - 1) := by ring
  refine ⟨hmono, fun n => ⟨sub_nonneg.mpr (hlt n).le, hbound n⟩, ?_⟩
  have hpow : Tendsto (fun n : ℕ => Real.exp q - q ^ n * (Real.exp q - 1)) atTop
      (𝓝 (Real.exp q)) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one h₀.le h₁).mul_const (Real.exp q - 1)
    rw [zero_mul] at this
    simpa using (tendsto_const_nhds (x := Real.exp q)).sub this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hpow tendsto_const_nhds (fun n => ?_)
    (fun n => (hlt n).le)
  have := hbound n
  simp only
  linarith
