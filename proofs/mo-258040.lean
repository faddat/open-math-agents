import OMAStatements.S_mo_258040
import Mathlib

namespace OMA258040

open Complex Polynomial
open scoped ComplexConjugate

theorem normsq_id (a z : ℂ) :
    ‖1 - conj a * z‖ ^ 2 - ‖z - a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re,
    Complex.one_im]
  ring

theorem factor_lt (a z : ℂ) (ha : 1 < ‖a‖) (hz : ‖z‖ < 1) :
    ‖(1 - conj a * z) / (z - a)‖ < 1 := by
  have hza : z - a ≠ 0 := by
    intro h; rw [sub_eq_zero] at h; rw [h] at hz; linarith
  have hpos : 0 < ‖z - a‖ := norm_pos_iff.mpr hza
  rw [norm_div, div_lt_one hpos]
  have h1 := normsq_id a z
  have h2 : (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) < 0 := by
    apply mul_neg_of_neg_of_pos
    · nlinarith [norm_nonneg a]
    · nlinarith [norm_nonneg z]
  nlinarith [norm_nonneg (1 - conj a * z), norm_nonneg (z - a)]

theorem factor_gt (a z : ℂ) (ha : 1 < ‖a‖) (hz : 1 < ‖z‖) (hza : z - a ≠ 0) :
    1 < ‖(1 - conj a * z) / (z - a)‖ := by
  have hpos : 0 < ‖z - a‖ := norm_pos_iff.mpr hza
  rw [norm_div, one_lt_div hpos]
  have h1 := normsq_id a z
  have h2 : 0 < (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
    apply mul_pos_of_neg_of_neg
    · nlinarith [norm_nonneg a]
    · nlinarith [norm_nonneg z]
  nlinarith [norm_nonneg (1 - conj a * z), norm_nonneg (z - a)]

theorem prod_lt_one_real {n : ℕ} (f : Fin n → ℝ) (hn : 0 < n) (h0 : ∀ j, 0 ≤ f j)
    (h1 : ∀ j, f j < 1) : ∏ j, f j < 1 := by
  have hj : (⟨0, hn⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
  rw [← Finset.mul_prod_erase _ _ hj]
  have hP : ∏ j ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), f j ≤ 1 :=
    Finset.prod_le_one (fun j _ => h0 j) (fun j _ => (h1 j).le)
  calc f ⟨0, hn⟩ * ∏ j ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), f j ≤ f ⟨0, hn⟩ * 1 :=
        mul_le_mul_of_nonneg_left hP (h0 _)
    _ < 1 := by rw [mul_one]; exact h1 _

theorem on_circle {n : ℕ} (a : Fin n → ℂ) (hn : 0 < n) (ha : ∀ j, 1 < ‖a j‖) (c : ℂ)
    (hc : ‖c‖ = 1) (z : ℂ) (hz : OMA.S_mo_258040.B a z = c) : ‖z‖ = 1 := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hB : ‖OMA.S_mo_258040.B a z‖ = ∏ j, ‖(1 - conj (a j) * z) / (z - a j)‖ := by
    unfold OMA.S_mo_258040.B; exact norm_prod _ _
  rcases lt_trichotomy ‖z‖ 1 with h | h | h
  · exfalso
    have := prod_lt_one_real (fun j => ‖(1 - conj (a j) * z) / (z - a j)‖) hn
      (fun j => norm_nonneg _) (fun j => factor_lt _ _ (ha j) h)
    rw [← hB, hz, hc] at this; exact lt_irrefl _ this
  · exact h
  · exfalso
    by_cases hp : ∃ j, z - a j = 0
    · obtain ⟨j, hj⟩ := hp
      have : OMA.S_mo_258040.B a z = 0 := by
        unfold OMA.S_mo_258040.B
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hj, div_zero])
      rw [this] at hz; rw [← hz, norm_zero] at hc; exact zero_ne_one hc
    push Not at hp
    have : ∏ _j : Fin n, (1 : ℝ) < ∏ j, ‖(1 - conj (a j) * z) / (z - a j)‖ :=
      Finset.prod_lt_prod_of_nonempty (fun j _ => one_pos)
        (fun j _ => factor_gt _ _ (ha j) h (hp j)) hne
    rw [Finset.prod_const_one, ← hB, hz, hc] at this; exact lt_irrefl _ this

noncomputable def P {n : ℕ} (a : Fin n → ℂ) (c : ℂ) : ℂ[X] :=
  ∏ j, (C 1 - C (conj (a j)) * X) - C c * ∏ j, (X - C (a j))

theorem P_eval {n : ℕ} (a : Fin n → ℂ) (c z : ℂ) :
    (P a c).eval z = ∏ j, (1 - conj (a j) * z) - c * ∏ j, (z - a j) := by
  simp [P, Polynomial.eval_prod]

theorem P_ne_zero {n : ℕ} (a : Fin n → ℂ) (hn : 0 < n) (ha : ∀ j, 1 < ‖a j‖) (c : ℂ)
    (hc : ‖c‖ = 1) : P a c ≠ 0 := by
  intro h
  have h0 := P_eval a c 0
  rw [h, Polynomial.eval_zero] at h0
  simp only [mul_zero, sub_zero, Finset.prod_const_one, zero_sub] at h0
  have h1 : ‖c * ∏ j, (-a j)‖ = 1 := by
    have : c * ∏ j, (-a j) = 1 := by linear_combination h0
    rw [this, norm_one]
  rw [norm_mul, hc, one_mul, norm_prod] at h1
  have h2 : ∏ _j : Fin n, (1 : ℝ) < ∏ j, ‖-a j‖ :=
    Finset.prod_lt_prod_of_nonempty (fun j _ => one_pos)
      (fun j _ => by rw [norm_neg]; exact ha j) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  rw [Finset.prod_const_one, h1] at h2; exact lt_irrefl _ h2

theorem fac1_deg (b : ℂ) : (C 1 - C b * X : ℂ[X]).natDegree ≤ 1 := by
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · rw [natDegree_C]; exact Nat.zero_le _
  · exact (natDegree_C_mul_le _ _).trans natDegree_X_le

theorem prod1_deg {n : ℕ} (a : Fin n → ℂ) :
    (∏ j, (C 1 - C (conj (a j)) * X : ℂ[X])).natDegree ≤ n := by
  refine (natDegree_prod_le _ _).trans ?_
  have : ∑ j, (C 1 - C (conj (a j)) * X : ℂ[X]).natDegree ≤ ∑ _j : Fin n, 1 :=
    Finset.sum_le_sum (fun j _ => fac1_deg _)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at this
  exact this

theorem prod2_deg {n : ℕ} (a : Fin n → ℂ) :
    (∏ j, (X - C (a j) : ℂ[X])).natDegree ≤ n := by
  refine (natDegree_prod_le _ _).trans ?_
  have : ∑ j, (X - C (a j) : ℂ[X]).natDegree ≤ ∑ _j : Fin n, 1 :=
    Finset.sum_le_sum (fun j _ => (natDegree_X_sub_C (a j)).le)
  simpa using this

theorem P_natDegree {n : ℕ} (a : Fin n → ℂ) (c : ℂ) : (P a c).natDegree ≤ n := by
  unfold P
  refine (natDegree_sub_le _ _).trans (max_le (prod1_deg a) ?_)
  exact (natDegree_C_mul_le _ _).trans (prod2_deg a)

theorem sol_mem_roots {n : ℕ} (a : Fin n → ℂ) (hn : 0 < n) (ha : ∀ j, 1 < ‖a j‖) (c : ℂ)
    (hc : ‖c‖ = 1) (z : ℂ) (hz : OMA.S_mo_258040.B a z = c) :
    z ∈ (P a c).roots.toFinset := by
  rw [Multiset.mem_toFinset, mem_roots (P_ne_zero a hn ha c hc), IsRoot, P_eval]
  have hp : ∀ j, z - a j ≠ 0 := by
    intro j hj
    have : OMA.S_mo_258040.B a z = 0 := by
      unfold OMA.S_mo_258040.B
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hj, div_zero])
    rw [this] at hz; rw [← hz, norm_zero] at hc; exact zero_ne_one hc
  have hd : ∏ j, (z - a j) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => hp j)
  unfold OMA.S_mo_258040.B at hz
  rw [Finset.prod_div_distrib, div_eq_iff hd] at hz
  rw [hz]; ring

theorem sol_finite {n : ℕ} (a : Fin n → ℂ) (hn : 0 < n) (ha : ∀ j, 1 < ‖a j‖) (c : ℂ)
    (hc : ‖c‖ = 1) : {z : ℂ | OMA.S_mo_258040.B a z = c}.Finite :=
  (Finset.finite_toSet (P a c).roots.toFinset).subset
    (fun z hz => sol_mem_roots a hn ha c hc z hz)

theorem sol_le {n : ℕ} (a : Fin n → ℂ) (hn : 0 < n) (ha : ∀ j, 1 < ‖a j‖) (c : ℂ)
    (hc : ‖c‖ = 1) : {z : ℂ | OMA.S_mo_258040.B a z = c}.ncard ≤ n := by
  calc {z : ℂ | OMA.S_mo_258040.B a z = c}.ncard
      ≤ ((P a c).roots.toFinset : Set ℂ).ncard :=
        Set.ncard_le_ncard (fun z hz => sol_mem_roots a hn ha c hc z hz)
          (Finset.finite_toSet _)
    _ = (P a c).roots.toFinset.card := Set.ncard_coe_finset _
    _ ≤ (P a c).roots.card := Multiset.toFinset_card_le _
    _ ≤ (P a c).natDegree := card_roots' _
    _ ≤ n := P_natDegree a c

theorem conj_eq (w : ℂ) : conj w = w * exp (-(2 * (arg w : ℂ)) * I) := by
  have hw : w = (‖w‖ : ℂ) * exp ((arg w : ℂ) * I) := (norm_mul_exp_arg_mul_I w).symm
  set r : ℝ := ‖w‖
  set β : ℝ := arg w
  rw [hw, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, mul_assoc, ← Complex.exp_add]
  congr 2
  ring

theorem factor_exp (a : ℂ) (ha : 1 < ‖a‖) (θ : ℝ) :
    (1 - conj a * exp (θ * I)) / (exp (θ * I) - a) =
      exp (((θ - 2 * arg a - 2 * arg (1 - exp (θ * I) / a) : ℝ) : ℂ) * I) := by
  set z := exp ((θ : ℂ) * I) with hz
  have hz1 : ‖z‖ = 1 := norm_exp_ofReal_mul_I θ
  have ha0 : a ≠ 0 := by intro h; rw [h, norm_zero] at ha; linarith
  have hza : z - a ≠ 0 := by
    intro h; rw [sub_eq_zero] at h; rw [← h, hz1] at ha; exact lt_irrefl _ ha
  have hzz : z * conj z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz1]; simp
  set u := 1 - z / a with hu_def
  have hu : z - a = -a * u := by rw [hu_def]; field_simp; ring
  have e1 : 1 - conj a * z = z * conj (-a * u) := by
    rw [← hu, map_sub, mul_sub, hzz]; ring
  have key : 1 - conj a * z =
      z * (z - a) * exp (-(2 * (arg a : ℂ)) * I) * exp (-(2 * (arg u : ℂ)) * I) := by
    rw [e1, map_mul, map_neg, conj_eq a, conj_eq u, hu]; ring
  rw [key]
  have : z * (z - a) * exp (-(2 * (arg a : ℂ)) * I) * exp (-(2 * (arg u : ℂ)) * I) / (z - a)
      = z * exp (-(2 * (arg a : ℂ)) * I) * exp (-(2 * (arg u : ℂ)) * I) := by
    field_simp
  rw [this, hz, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

noncomputable def psi {n : ℕ} (a : Fin n → ℂ) (θ : ℝ) : ℝ :=
  ∑ j, (θ - 2 * arg (a j) - 2 * arg (1 - exp (θ * I) / a j))

theorem B_exp {n : ℕ} (a : Fin n → ℂ) (ha : ∀ j, 1 < ‖a j‖) (θ : ℝ) :
    OMA.S_mo_258040.B a (exp (θ * I)) = exp ((psi a θ : ℂ) * I) := by
  unfold OMA.S_mo_258040.B psi
  rw [Finset.prod_congr rfl (fun j _ => factor_exp (a j) (ha j) θ), ← Complex.exp_sum]
  congr 1
  rw [Complex.ofReal_sum, Finset.sum_mul]

theorem psi_periodic {n : ℕ} (a : Fin n → ℂ) (θ : ℝ) :
    psi a (θ + 2 * Real.pi) = psi a θ + n * (2 * Real.pi) := by
  have he : exp (((θ + 2 * Real.pi : ℝ) : ℂ) * I) = exp ((θ : ℂ) * I) := by
    push_cast; rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  unfold psi
  rw [he]
  have : ∀ j, (θ + 2 * Real.pi - 2 * arg (a j) - 2 * arg (1 - exp ((θ : ℂ) * I) / a j)) =
      (θ - 2 * arg (a j) - 2 * arg (1 - exp ((θ : ℂ) * I) / a j)) + 2 * Real.pi := by
    intro j; ring
  simp_rw [this]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem psi_cont {n : ℕ} (a : Fin n → ℂ) (ha : ∀ j, 1 < ‖a j‖) : Continuous (psi a) := by
  unfold psi
  apply continuous_finsetSum
  intro j _
  have hc : Continuous fun θ : ℝ => arg (1 - exp ((θ : ℂ) * I) / a j) := by
    rw [continuous_iff_continuousAt]
    intro θ
    have hin : (1 - exp ((θ : ℂ) * I) / a j) ∈ slitPlane := by
      rw [mem_slitPlane_iff]
      left
      have h1 : ‖exp ((θ : ℂ) * I) / a j‖ < 1 := by
        rw [norm_div, norm_exp_ofReal_mul_I, div_lt_one (by linarith [ha j])]
        exact ha j
      have h2 := Complex.re_le_norm (exp ((θ : ℂ) * I) / a j)
      rw [Complex.sub_re, Complex.one_re]
      linarith
    exact ContinuousAt.comp (g := arg) (f := fun θ : ℝ => 1 - exp ((θ : ℂ) * I) / a j)
      (continuousAt_arg hin)
      (by fun_prop : Continuous fun θ : ℝ => 1 - exp ((θ : ℂ) * I) / a j).continuousAt
  exact (continuous_id.sub continuous_const).sub (continuous_const.mul hc)

theorem exp_inj (θ θ' : ℝ) (h1 : θ ∈ Set.Ico 0 (2 * Real.pi)) (h2 : θ' ∈ Set.Ico 0 (2 * Real.pi))
    (h : exp ((θ : ℂ) * I) = exp ((θ' : ℂ) * I)) : θ = θ' := by
  rw [Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨k, hk⟩ := h
  have hk2 : θ = θ' + k * (2 * Real.pi) := by
    have := congrArg Complex.im hk
    simpa using this
  have hpi := Real.pi_pos
  have hlt : (k : ℝ) < 1 := by
    by_contra hcon; push Not at hcon
    nlinarith [h1.1, h1.2, h2.1, h2.2]
  have hgt : (-1 : ℝ) < k := by
    by_contra hcon; push Not at hcon
    nlinarith [h1.1, h1.2, h2.1, h2.2]
  have hk0 : k = 0 := by
    have a1 : k < 1 := by exact_mod_cast hlt
    have a2 : -1 < k := by exact_mod_cast hgt
    omega
  rw [hk2, hk0]; simp

theorem sol_ge {n : ℕ} (a : Fin n → ℂ) (ha : ∀ j, 1 < ‖a j‖) (c : ℂ) (t0 : ℝ)
    (hc : exp ((t0 : ℂ) * I) = c) (hfin : {z : ℂ | OMA.S_mo_258040.B a z = c}.Finite) :
    n ≤ {z : ℂ | OMA.S_mo_258040.B a z = c}.ncard := by
  have hpi := Real.pi_pos
  set x : ℝ := (psi a 0 - t0) / (2 * Real.pi) with hx_def
  set m : ℤ := ⌈x⌉ with hm
  have hx : psi a 0 - t0 = x * (2 * Real.pi) := by rw [hx_def]; field_simp
  have hm1 : x ≤ m := Int.le_ceil x
  have hm2 : (m : ℝ) < x + 1 := Int.ceil_lt_add_one x
  set v : Fin n → ℝ := fun k => t0 + 2 * Real.pi * (m + (k : ℕ)) with hv
  have hp := psi_periodic a 0
  rw [zero_add] at hp
  have hv_lo : ∀ k : Fin n, psi a 0 ≤ v k := by
    intro k
    have hk : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
    simp only [hv]
    nlinarith
  have hv_hi : ∀ k : Fin n, v k < psi a (2 * Real.pi) := by
    intro k
    have hk : ((k : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
    simp only [hv]
    rw [hp]
    nlinarith
  have hθ : ∀ k : Fin n, ∃ θ ∈ Set.Ico 0 (2 * Real.pi), psi a θ = v k := by
    intro k
    obtain ⟨θ, hθ, hθv⟩ := intermediate_value_Icc (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      (psi_cont a ha).continuousOn ⟨hv_lo k, (hv_hi k).le⟩
    refine ⟨θ, ⟨hθ.1, lt_of_le_of_ne hθ.2 ?_⟩, hθv⟩
    rintro rfl
    have := hv_hi k
    linarith
  choose θ hθI hθv using hθ
  set f : Fin n → ℂ := fun k => exp ((θ k : ℂ) * I) with hf
  have hinj : Function.Injective f := by
    intro k l hkl
    have h1 := exp_inj _ _ (hθI k) (hθI l) hkl
    have h2 : v k = v l := by rw [← hθv k, ← hθv l, h1]
    simp only [hv] at h2
    have h3 : ((k : ℕ) : ℝ) = ((l : ℕ) : ℝ) := by
      have : 2 * Real.pi * ((k : ℕ) : ℝ) = 2 * Real.pi * ((l : ℕ) : ℝ) := by linarith
      exact mul_left_cancel₀ (by positivity) this
    exact Fin.ext (by exact_mod_cast h3)
  have hsub : Set.range f ⊆ {z : ℂ | OMA.S_mo_258040.B a z = c} := by
    rintro _ ⟨k, rfl⟩
    show OMA.S_mo_258040.B a (exp ((θ k : ℂ) * I)) = c
    rw [B_exp a ha, hθv k, ← hc, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨m + (k : ℕ), ?_⟩
    simp only [hv]
    push_cast
    ring
  calc n = Nat.card (Fin n) := by simp
    _ = (Set.range f).ncard := (Set.ncard_range_of_injective hinj).symm
    _ ≤ _ := Set.ncard_le_ncard hsub hfin

end OMA258040

theorem OMA.solution : type_of% @OMA.S_mo_258040.main := by
  intro n a hn ha c hc
  have hc1 : ‖c‖ = 1 := by rcases hc with rfl | rfl <;> simp
  obtain ⟨t0, ht0⟩ : ∃ t0 : ℝ, Complex.exp ((t0 : ℂ) * Complex.I) = c := by
    rcases hc with rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨Real.pi, Complex.exp_pi_mul_I⟩
  refine ⟨fun z hz => OMA258040.on_circle a hn ha c hc1 z hz, le_antisymm
    (OMA258040.sol_le a hn ha c hc1) ?_⟩
  exact OMA258040.sol_ge a ha c t0 ht0 (OMA258040.sol_finite a hn ha c hc1)
