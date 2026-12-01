import OMAStatements.S_mo_460574
import Mathlib

namespace R460
open OMA.S_mo_460574 Filter Topology Set

variable {n : ℕ}

noncomputable def F (x : ℝ × (Fin n → ℝ) × (Fin n → ℝ)) : EReal := renyiDiv x.1 x.2.1 x.2.2

def Sset (n : ℕ) : Set (ℝ × (Fin n → ℝ) × (Fin n → ℝ)) :=
  Ioi 0 ×ˢ (stdSimplex ℝ (Fin n) ×ˢ stdSimplex ℝ (Fin n))

lemma lsc_of_lower {X : Type*} [TopologicalSpace X] {f : X → EReal} {s : Set X} {x0 : X}
    (g : X → ℝ) (hg : ContinuousWithinAt g s x0) (hle : ∀ᶠ x in 𝓝[s] x0, (g x : EReal) ≤ f x)
    (h0 : f x0 ≤ g x0) : LowerSemicontinuousWithinAt f s x0 := by
  intro y hy
  have h1 : ∀ᶠ x in 𝓝[s] x0, y < (g x : EReal) :=
    ((continuous_coe_real_ereal.tendsto _).comp hg).eventually (lt_mem_nhds (hy.trans_le h0))
  filter_upwards [h1, hle] with x h1 h2 using h1.trans_le h2

lemma lsc_of_top {X : Type*} [TopologicalSpace X] {f : X → EReal} {s : Set X} {x0 : X}
    (h : ∀ M : ℝ, ∀ᶠ x in 𝓝[s] x0, (M : EReal) < f x) : LowerSemicontinuousWithinAt f s x0 := by
  intro y hy
  induction y using EReal.rec with
  | bot => filter_upwards [h 0] with x hx using (EReal.bot_lt_coe 0).trans hx
  | coe r => exact h r
  | top => exact absurd hy (not_top_lt)

lemma term_cont (x0 : ℝ × (Fin n → ℝ) × (Fin n → ℝ)) (i : Fin n) (ha : 0 < x0.1)
    (hq : x0.2.2 i ≠ 0 ∨ 0 < 1 - x0.1) :
    ContinuousAt (fun x : ℝ × (Fin n → ℝ) × (Fin n → ℝ) => x.2.1 i ^ x.1 * x.2.2 i ^ (1 - x.1))
      x0 := by
  apply ContinuousAt.mul
  · exact ContinuousAt.rpow ((continuous_apply i).continuousAt.comp
      (continuous_fst.comp continuous_snd).continuousAt) continuousAt_fst (Or.inr ha)
  · exact ContinuousAt.rpow ((continuous_apply i).continuousAt.comp
      (continuous_snd.comp continuous_snd).continuousAt) (continuousAt_const.sub continuousAt_fst) hq

lemma ps_cont (x0 : ℝ × (Fin n → ℝ) × (Fin n → ℝ)) (ha : 0 < x0.1) (ha1 : x0.1 < 1) :
    ContinuousAt (fun x : ℝ × (Fin n → ℝ) × (Fin n → ℝ) => powerSum x.1 x.2.1 x.2.2) x0 := by
  unfold powerSum
  exact tendsto_finsetSum _ (fun i _ => term_cont x0 i ha (Or.inr (by linarith)))


lemma ps_pos (α : ℝ) (p q : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 ≤ q j) (i : Fin n)
    (hpi : p i ≠ 0) (hqi : q i ≠ 0) : 0 < powerSum α p q := by
  unfold powerSum
  apply Finset.sum_pos' (fun j _ => mul_nonneg (Real.rpow_nonneg (hp j) _)
    (Real.rpow_nonneg (hq j) _))
  exact ⟨i, Finset.mem_univ _, mul_pos (Real.rpow_pos_of_pos (lt_of_le_of_ne (hp i) (Ne.symm hpi)) _)
    (Real.rpow_pos_of_pos (lt_of_le_of_ne (hq i) (Ne.symm hqi)) _)⟩

lemma cont_p (i : Fin n) : Continuous (fun x : ℝ × (Fin n → ℝ) × (Fin n → ℝ) => x.2.1 i) :=
  (continuous_apply i).comp (continuous_fst.comp continuous_snd)

lemma cont_q (i : Fin n) : Continuous (fun x : ℝ × (Fin n → ℝ) × (Fin n → ℝ) => x.2.2 i) :=
  (continuous_apply i).comp (continuous_snd.comp continuous_snd)

lemma caseA (x0 : ℝ × (Fin n → ℝ) × (Fin n → ℝ)) (hx0 : x0 ∈ Sset n) (h1 : x0.1 < 1) :
    LowerSemicontinuousWithinAt F (Sset n) x0 := by
  obtain ⟨ha, hp, hq⟩ := hx0
  have ha : 0 < x0.1 := ha
  have hS : ∀ᶠ x in 𝓝[Sset n] x0, x ∈ Sset n := self_mem_nhdsWithin
  have hlt : ∀ᶠ x in 𝓝[Sset n] x0, x.1 < 1 :=
    nhdsWithin_le_nhds (continuousAt_fst.eventually (gt_mem_nhds h1))
  by_cases hov : ∃ i, x0.2.1 i ≠ 0 ∧ x0.2.2 i ≠ 0
  · obtain ⟨i, hpi, hqi⟩ := hov
    have hpos0 := ps_pos x0.1 x0.2.1 x0.2.2 hp.1 hq.1 i hpi hqi
    have hgc : ContinuousAt (fun x : ℝ × (Fin n → ℝ) × (Fin n → ℝ) =>
        1 / (x.1 - 1) * Real.log (powerSum x.1 x.2.1 x.2.2)) x0 :=
      (continuousAt_const.div (continuousAt_fst.sub continuousAt_const)
        (sub_ne_zero.mpr h1.ne)).mul ((ps_cont x0 ha h1).log hpos0.ne')
    have hov' : ∀ᶠ x in 𝓝[Sset n] x0, x.2.1 i ≠ 0 ∧ x.2.2 i ≠ 0 :=
      nhdsWithin_le_nhds (((cont_p i).continuousAt.eventually_ne hpi).and
        ((cont_q i).continuousAt.eventually_ne hqi))
    refine lsc_of_lower _ hgc.continuousWithinAt ?_ ?_
    · filter_upwards [hlt, hov'] with x hx1 hx2
      have hex : ∃ j, x.2.1 j ≠ 0 ∧ x.2.2 j ≠ 0 := ⟨i, hx2⟩
      simp only [F, renyiDiv, if_pos hx1, if_pos hex, le_refl]
    · have hex : ∃ j, x0.2.1 j ≠ 0 ∧ x0.2.2 j ≠ 0 := ⟨i, hpi, hqi⟩
      simp only [F, renyiDiv, if_pos h1, if_pos hex, le_refl]
  · apply lsc_of_top
    intro M
    push Not at hov
    have hP0 : powerSum x0.1 x0.2.1 x0.2.2 = 0 := by
      unfold powerSum
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : x0.2.1 j = 0
      · rw [hj, Real.zero_rpow ha.ne', zero_mul]
      · rw [hov j hj, Real.zero_rpow (by linarith), mul_zero]
    have hev : ∀ᶠ x in 𝓝[Sset n] x0, powerSum x.1 x.2.1 x.2.2 < min 1 (Real.exp (-M)) :=
      nhdsWithin_le_nhds ((ps_cont x0 ha h1).eventually (gt_mem_nhds (by show powerSum x0.1 x0.2.1 x0.2.2 < _; rw [hP0]; positivity)))
    filter_upwards [hS, hlt, hev] with x hxS hx1 hxP
    obtain ⟨hxa, hxp, hxq⟩ := hxS
    have hxa : 0 < x.1 := hxa
    simp only [F, renyiDiv, if_pos hx1]
    split_ifs with hov2
    · obtain ⟨j, hpj, hqj⟩ := hov2
      have hPpos := ps_pos x.1 x.2.1 x.2.2 hxp.1 hxq.1 j hpj hqj
      rw [EReal.coe_lt_coe_iff]
      have hlog : Real.log (powerSum x.1 x.2.1 x.2.2) < -M := by
        rw [Real.log_lt_iff_lt_exp hPpos]; exact lt_of_lt_of_le hxP (min_le_right _ _)
      have hlog0 : Real.log (powerSum x.1 x.2.1 x.2.2) < 0 :=
        Real.log_neg hPpos (lt_of_lt_of_le hxP (min_le_left _ _))
      have hne : x.1 - 1 ≠ 0 := sub_ne_zero.mpr hx1.ne
      have : 1 / (x.1 - 1) * Real.log (powerSum x.1 x.2.1 x.2.2) =
          (-Real.log (powerSum x.1 x.2.1 x.2.2)) / (1 - x.1) := by
        rw [show 1 - x.1 = -(x.1 - 1) by ring, neg_div_neg_eq, div_mul_eq_mul_div, one_mul]
      rw [this, lt_div_iff₀ (by linarith)]
      nlinarith
    · exact EReal.coe_lt_top M


lemma term_nonneg (α : ℝ) (p q : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 ≤ q j) (j : Fin n) :
    0 ≤ p j ^ α * q j ^ (1 - α) :=
  mul_nonneg (Real.rpow_nonneg (hp j) _) (Real.rpow_nonneg (hq j) _)

lemma exists_pos_of_simplex (p : Fin n → ℝ) (hp : p ∈ stdSimplex ℝ (Fin n)) : ∃ i, p i ≠ 0 := by
  by_contra h
  push Not at h
  have := hp.2
  simp [h] at this

lemma caseB (x0 : ℝ × (Fin n → ℝ) × (Fin n → ℝ)) (hx0 : x0 ∈ Sset n) (h1 : 1 < x0.1) :
    LowerSemicontinuousWithinAt F (Sset n) x0 := by
  obtain ⟨ha, hp, hq⟩ := hx0
  have ha : 0 < x0.1 := ha
  have hS : ∀ᶠ x in 𝓝[Sset n] x0, x ∈ Sset n := self_mem_nhdsWithin
  have hgt : ∀ᶠ x in 𝓝[Sset n] x0, 1 < x.1 :=
    nhdsWithin_le_nhds (continuousAt_fst.eventually (lt_mem_nhds h1))
  by_cases hac : ∀ i, x0.2.2 i = 0 → x0.2.1 i = 0
  · let I := Finset.univ.filter (fun i => x0.2.2 i ≠ 0)
    let G := fun x : ℝ × (Fin n → ℝ) × (Fin n → ℝ) => ∑ i ∈ I, x.2.1 i ^ x.1 * x.2.2 i ^ (1 - x.1)
    have hGc : ContinuousAt G x0 := tendsto_finsetSum _ (fun i hi =>
      term_cont x0 i ha (Or.inl (Finset.mem_filter.mp hi).2))
    have hG0 : G x0 = powerSum x0.1 x0.2.1 x0.2.2 := by
      unfold powerSum
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      have hqj : x0.2.2 j = 0 := by simpa [I] using hj
      rw [hac j hqj, Real.zero_rpow ha.ne', zero_mul]
    obtain ⟨i, hpi⟩ := exists_pos_of_simplex _ hp
    have hqi : x0.2.2 i ≠ 0 := fun h => hpi (hac i h)
    have hGpos : 0 < G x0 := by rw [hG0]; exact ps_pos _ _ _ hp.1 hq.1 i hpi hqi
    have hgc : ContinuousAt (fun x : ℝ × (Fin n → ℝ) × (Fin n → ℝ) =>
        1 / (x.1 - 1) * Real.log (G x)) x0 :=
      (continuousAt_const.div (continuousAt_fst.sub continuousAt_const)
        (sub_ne_zero.mpr h1.ne')).mul (hGc.log hGpos.ne')
    refine lsc_of_lower _ hgc.continuousWithinAt ?_ ?_
    · have hGev : ∀ᶠ x in 𝓝[Sset n] x0, 0 < G x :=
        nhdsWithin_le_nhds (hGc.eventually (lt_mem_nhds hGpos))
      filter_upwards [hS, hgt, hGev] with x hxS hx1 hxG
      obtain ⟨_, hxp, hxq⟩ := hxS
      simp only [F, renyiDiv, if_neg (not_lt.mpr hx1.le)]
      split_ifs with hac2 hα
      · exact absurd hα hx1.ne'
      · rw [EReal.coe_le_coe_iff]
        apply mul_le_mul_of_nonneg_left _ (by have : 0 < x.1 - 1 := by linarith
                                              positivity)
        apply Real.log_le_log hxG
        unfold powerSum
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun j _ _ => term_nonneg _ _ _ hxp.1 hxq.1 j)
      · exact le_top
    · simp only [F, renyiDiv, if_neg (not_lt.mpr h1.le), if_pos hac, if_neg h1.ne', hG0, le_refl]
  · apply lsc_of_top
    intro M
    push Not at hac
    obtain ⟨i0, hq0, hp0⟩ := hac
    have hp0pos : 0 < x0.2.1 i0 := lt_of_le_of_ne (hp.1 i0) (Ne.symm hp0)
    set c := x0.2.1 i0 / 2 with hc
    set C := 2 * (x0.1 + 1) / (x0.1 - 1) with hC
    have hCpos : 0 < C := by rw [hC]; apply div_pos <;> linarith
    have e1 : ∀ᶠ x in 𝓝[Sset n] x0, x.1 < x0.1 + 1 :=
      nhdsWithin_le_nhds (continuousAt_fst.eventually (gt_mem_nhds (by linarith)))
    have e2 : ∀ᶠ x in 𝓝[Sset n] x0, (x0.1 + 1) / 2 < x.1 :=
      nhdsWithin_le_nhds (continuousAt_fst.eventually (lt_mem_nhds (by linarith)))
    have e3 : ∀ᶠ x in 𝓝[Sset n] x0, c < x.2.1 i0 :=
      nhdsWithin_le_nhds ((cont_p i0).continuousAt.eventually (lt_mem_nhds (by rw [hc]; linarith)))
    have e4 : ∀ᶠ x in 𝓝[Sset n] x0, x.2.2 i0 < Real.exp (C * Real.log c - M) :=
      nhdsWithin_le_nhds ((cont_q i0).continuousAt.eventually
        (gt_mem_nhds (by show x0.2.2 i0 < _; rw [hq0]; positivity)))
    filter_upwards [hS, hgt, e1, e2, e3, e4] with x hxS hx1 hxa hxb hxp0 hxq0
    obtain ⟨_, hxp, hxq⟩ := hxS
    simp only [F, renyiDiv, if_neg (not_lt.mpr hx1.le)]
    split_ifs with hac2 hα
    · exact absurd hα hx1.ne'
    · have hpi : 0 < x.2.1 i0 := by linarith [show 0 < c by rw [hc]; linarith]
      have hqi : 0 < x.2.2 i0 :=
        lt_of_le_of_ne (hxq.1 i0) (fun h => hpi.ne' (hac2 i0 h.symm))
      have hcpos : 0 < c := by rw [hc]; linarith
      have hT : 0 < x.2.1 i0 ^ x.1 * x.2.2 i0 ^ (1 - x.1) :=
        mul_pos (Real.rpow_pos_of_pos hpi _) (Real.rpow_pos_of_pos hqi _)
      have hTle : x.2.1 i0 ^ x.1 * x.2.2 i0 ^ (1 - x.1) ≤ powerSum x.1 x.2.1 x.2.2 := by
        unfold powerSum
        exact Finset.single_le_sum (f := fun j => x.2.1 j ^ x.1 * x.2.2 j ^ (1 - x.1))
          (fun j _ => term_nonneg _ _ _ hxp.1 hxq.1 j) (Finset.mem_univ i0)
      have hlog := Real.log_le_log hT hTle
      rw [Real.log_mul (Real.rpow_pos_of_pos hpi _).ne' (Real.rpow_pos_of_pos hqi _).ne',
        Real.log_rpow hpi, Real.log_rpow hqi] at hlog
      have hd : 0 < x.1 - 1 := by linarith
      have hlp : Real.log (x.2.1 i0) ≤ 0 := Real.log_nonpos hpi.le (by
        have := hxp.2
        calc x.2.1 i0 ≤ ∑ j, x.2.1 j :=
              Finset.single_le_sum (fun j _ => hxp.1 j) (Finset.mem_univ i0)
          _ = 1 := this)
      have hlc : Real.log c ≤ Real.log (x.2.1 i0) := Real.log_le_log hcpos hxp0.le
      have hlq : Real.log (x.2.2 i0) < C * Real.log c - M := by
        rw [Real.log_lt_iff_lt_exp hqi]; exact hxq0
      have hratio : x.1 / (x.1 - 1) ≤ C := by
        rw [hC, div_le_div_iff₀ hd (by linarith)]
        nlinarith
      rw [EReal.coe_lt_coe_iff]
      have key : x.1 / (x.1 - 1) * Real.log (x.2.1 i0) - Real.log (x.2.2 i0) ≤
          1 / (x.1 - 1) * Real.log (powerSum x.1 x.2.1 x.2.2) := by
        have : x.1 / (x.1 - 1) * Real.log (x.2.1 i0) - Real.log (x.2.2 i0) =
            1 / (x.1 - 1) * (x.1 * Real.log (x.2.1 i0) + (1 - x.1) * Real.log (x.2.2 i0)) := by
          field_simp
          ring
        rw [this]
        exact mul_le_mul_of_nonneg_left hlog (by positivity)
      have h3 : C * Real.log c ≤ x.1 / (x.1 - 1) * Real.log (x.2.1 i0) := by
        have h4 : C * Real.log (x.2.1 i0) ≤ x.1 / (x.1 - 1) * Real.log (x.2.1 i0) :=
          mul_le_mul_of_nonpos_right hratio hlp
        have h5 : C * Real.log c ≤ C * Real.log (x.2.1 i0) := mul_le_mul_of_nonneg_left hlc hCpos.le
        linarith
      linarith
    · exact EReal.coe_lt_top M


lemma tb1 (α p q : ℝ) (hp : 0 < p) (hq : 0 < q) (ht : 0 < 1 - α)
    (hb : |(1 - α) * (Real.log q - Real.log p)| ≤ 1) :
    p * (Real.log p - Real.log q) - (1 - α) * p * (Real.log q - Real.log p) ^ 2 ≤
      (p - p ^ α * q ^ (1 - α)) / (1 - α) := by
  set t := 1 - α
  set l := Real.log q - Real.log p
  have hT : p ^ α * q ^ (1 - α) = p * Real.exp (t * l) := by
    rw [Real.rpow_def_of_pos hp, Real.rpow_def_of_pos hq, ← Real.exp_add]
    conv_rhs => rw [← Real.exp_log hp, ← Real.exp_add]
    congr 1
    simp only [t, l]
    ring
  rw [hT, le_div_iff₀ ht]
  have h1 := Real.abs_exp_sub_one_sub_id_le hb
  have h2 : Real.exp (t * l) - 1 - t * l ≤ (t * l) ^ 2 := le_trans (le_abs_self _) h1
  have : p * (Real.exp (t * l) - 1 - t * l) ≤ p * (t * l) ^ 2 := mul_le_mul_of_nonneg_left h2 hp.le
  simp only [l] at this ⊢
  nlinarith

lemma tb2 (α p q : ℝ) (hp : 0 ≤ p) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (ht : 0 < 1 - α)
    (ht2 : 1 - α ≤ 1 / 2) :
    -2 * Real.sqrt p ≤ (p - p ^ α * q ^ (1 - α)) / (1 - α) := by
  set t := 1 - α
  rw [le_div_iff₀ ht]
  have hα : 0 < α := by linarith
  have hqt : q ^ t ≤ 1 := Real.rpow_le_one hq0 hq1 ht.le
  have h1 : p ^ α * q ^ t ≤ p ^ α := by
    calc p ^ α * q ^ t ≤ p ^ α * 1 := mul_le_mul_of_nonneg_left hqt (Real.rpow_nonneg hp _)
      _ = p ^ α := mul_one _
  rcases hp.eq_or_lt with h0 | hpos
  · subst h0; rw [Real.zero_rpow hα.ne']; simp
  · -- p ^ α ≤ p + 2 t sqrt p
    have hs : 0 < Real.sqrt p := Real.sqrt_pos.mpr hpos
    have hx : -1 ≤ p ^ (-(1 / 2 : ℝ)) - 1 := by
      have := Real.rpow_nonneg hpos.le (-(1 / 2 : ℝ)); linarith
    have hb := rpow_one_add_le_one_add_mul_self hx (by linarith : (0:ℝ) ≤ 2 * t)
      (by linarith : 2 * t ≤ 1)
    rw [add_sub_cancel, ← Real.rpow_mul hpos.le] at hb
    have hpa : p ^ α = p * p ^ (-(1 / 2 : ℝ) * (2 * t)) := by
      rw [← Real.rpow_one_add' hpos.le (by simp only [t]; nlinarith : (1:ℝ) + -(1 / 2) * (2 * t) ≠ 0)]
      congr 1; simp only [t]; ring
    have hsq : p * p ^ (-(1 / 2 : ℝ)) = Real.sqrt p := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hpos.le (by norm_num)]; norm_num
    have : p ^ α ≤ p + 2 * t * Real.sqrt p := by
      rw [hpa, ← hsq]
      have := mul_le_mul_of_nonneg_left hb hpos.le
      nlinarith
    nlinarith

lemma tb3 (α p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (ht : 0 < 1 - α) (hα : 0 < α) :
    p - q ≤ (p - p ^ α * q ^ (1 - α)) / (1 - α) := by
  rw [le_div_iff₀ ht]
  have := Real.geom_mean_le_arith_mean2_weighted hα.le ht.le hp hq (by ring)
  nlinarith

lemma kb1 (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hac : q = 0 → p = 0) :
    p - q ≤ p * Real.log (p / q) := by
  rcases hp.eq_or_lt with h0 | hpos
  · subst h0; simp; linarith
  · have hqpos : 0 < q := lt_of_le_of_ne hq (fun h => hpos.ne' (hac h.symm))
    have := Real.log_le_sub_one_of_pos (div_pos hqpos hpos)
    rw [Real.log_div hqpos.ne' hpos.ne'] at this
    rw [Real.log_div hpos.ne' hqpos.ne']
    have h2 : p * (Real.log q - Real.log p) ≤ p * (q / p - 1) := mul_le_mul_of_nonneg_left this hpos.le
    have h3 : p * (q / p - 1) = q - p := by field_simp
    rw [h3] at h2
    nlinarith


lemma jensen (α : ℝ) (hα : 1 < α) (p q : Fin n → ℝ) (hp : p ∈ stdSimplex ℝ (Fin n))
    (hq : q ∈ stdSimplex ℝ (Fin n)) (hac : ∀ i, q i = 0 → p i = 0) :
    (α - 1) * ∑ i, p i * Real.log (p i / q i) ≤ Real.log (powerSum α p q) := by
  classical
  let x : Fin n → ℝ := fun i => if p i = 0 then 1 else (p i / q i) ^ (α - 1)
  have hqpos : ∀ i, p i ≠ 0 → 0 < q i := fun i hi =>
    lt_of_le_of_ne (hq.1 i) (fun h => hi (hac i h.symm))
  have hppos : ∀ i, p i ≠ 0 → 0 < p i := fun i hi => lt_of_le_of_ne (hp.1 i) (Ne.symm hi)
  have hxpos : ∀ i, 0 < x i := by
    intro i; simp only [x]; split_ifs with h
    · exact one_pos
    · exact Real.rpow_pos_of_pos (div_pos (hppos i h) (hqpos i h)) _
  have hsum : ∑ i, p i • x i = powerSum α p q := by
    unfold powerSum
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [x, smul_eq_mul]
    split_ifs with h
    · rw [h, Real.zero_rpow (by linarith)]; simp
    · have hp' := hppos i h
      have hq' := hqpos i h
      rw [Real.rpow_def_of_pos (div_pos hp' hq'), Real.rpow_def_of_pos hp',
        Real.rpow_def_of_pos hq', ← Real.exp_add, Real.log_div hp'.ne' hq'.ne']
      conv_lhs => rw [← Real.exp_log hp', ← Real.exp_add]
      congr 1
      simp only [Real.log_exp]
      ring
  have hJ := (strictConcaveOn_log_Ioi.concaveOn).le_map_sum (t := Finset.univ) (w := p) (p := x)
    (fun i _ => hp.1 i) hp.2 (fun i _ => hxpos i)
  rw [hsum] at hJ
  refine le_trans (le_of_eq ?_) hJ
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [x, smul_eq_mul]
  split_ifs with h
  · rw [h]; simp
  · rw [Real.log_rpow (div_pos (hppos i h) (hqpos i h))]
    ring

lemma one_sub_ps (α : ℝ) (p q : Fin n → ℝ) (hp : p ∈ stdSimplex ℝ (Fin n)) :
    1 - powerSum α p q = ∑ i, (p i - p i ^ α * q i ^ (1 - α)) := by
  rw [Finset.sum_sub_distrib, hp.2]
  rfl


lemma H_le_KL (P0 Q0 p q : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hac : ∀ i, q i = 0 → p i = 0) (hQ : ∀ i, Q0 i ≠ 0 → q i ≠ 0) :
    ∑ i, (if Q0 i ≠ 0 then p i * Real.log (p i) - p i * Real.log (q i) else p i - q i) ≤
      ∑ i, p i * Real.log (p i / q i) := by
  refine Finset.sum_le_sum (fun i _ => ?_)
  split_ifs with h
  · rcases (hp i).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · rw [Real.log_div hpos.ne' (hQ i h), mul_sub]
  · exact kb1 _ _ (hp i) (hq i) (hac i)

lemma L_le (α : ℝ) (P0 p q : Fin n → ℝ) (hp : p ∈ stdSimplex ℝ (Fin n))
    (hq : q ∈ stdSimplex ℝ (Fin n)) (ht : 0 < 1 - α) (ht2 : 1 - α ≤ 1 / 2)
    (hc : ∀ i, P0 i ≠ 0 → 0 < p i ∧ 0 < q i ∧ |(1 - α) * (Real.log (q i) - Real.log (p i))| ≤ 1) :
    ∑ i, (if P0 i ≠ 0 then p i * (Real.log (p i) - Real.log (q i)) -
        (1 - α) * p i * (Real.log (q i) - Real.log (p i)) ^ 2 else -2 * Real.sqrt (p i)) ≤
      (1 - powerSum α p q) / (1 - α) := by
  rw [one_sub_ps α p q hp, Finset.sum_div]
  refine Finset.sum_le_sum (fun i _ => ?_)
  split_ifs with h
  · obtain ⟨h1, h2, h3⟩ := hc i h
    exact tb1 α (p i) (q i) h1 h2 ht h3
  · have hq1 : q i ≤ 1 := by
      calc q i ≤ ∑ j, q j := Finset.single_le_sum (fun j _ => hq.1 j) (Finset.mem_univ i)
        _ = 1 := hq.2
    exact tb2 α (p i) (q i) (hp.1 i) (hq.1 i) hq1 ht ht2

lemma neglog (α P : ℝ) (hP : 0 < P) (ht : 0 < 1 - α) :
    (1 - P) / (1 - α) ≤ 1 / (α - 1) * Real.log P := by
  have h := Real.log_le_sub_one_of_pos hP
  rw [show 1 / (α - 1) * Real.log P = (-Real.log P) / (1 - α) by
    rw [show 1 - α = -(α - 1) by ring, neg_div_neg_eq, div_mul_eq_mul_div, one_mul]]
  exact div_le_div_of_nonneg_right (by linarith) ht.le


lemma caseC1 (x0 : ℝ × (Fin n → ℝ) × (Fin n → ℝ)) (hx0 : x0 ∈ Sset n) (h1 : x0.1 = 1)
    (hac0 : ∀ i, x0.2.2 i = 0 → x0.2.1 i = 0) :
    LowerSemicontinuousWithinAt F (Sset n) x0 := by
  obtain ⟨ha, hp, hq⟩ := hx0
  set P0 := x0.2.1 with hP0
  set Q0 := x0.2.2 with hQ0
  let H := fun x : ℝ × (Fin n → ℝ) × (Fin n → ℝ) => ∑ i, (if Q0 i ≠ 0 then
    x.2.1 i * Real.log (x.2.1 i) - x.2.1 i * Real.log (x.2.2 i) else x.2.1 i - x.2.2 i)
  let L := fun x : ℝ × (Fin n → ℝ) × (Fin n → ℝ) => ∑ i, (if P0 i ≠ 0 then
    x.2.1 i * (Real.log (x.2.1 i) - Real.log (x.2.2 i)) -
      (1 - x.1) * x.2.1 i * (Real.log (x.2.2 i) - Real.log (x.2.1 i)) ^ 2
    else -2 * Real.sqrt (x.2.1 i))
  have hPQ : ∀ i, P0 i ≠ 0 → Q0 i ≠ 0 := fun i h hq0 => h (hac0 i hq0)
  have hHc : ContinuousAt H x0 := by
    refine tendsto_finsetSum _ (fun i _ => ?_)
    show ContinuousAt (fun x : ℝ × (Fin n → ℝ) × (Fin n → ℝ) => if Q0 i ≠ 0 then
      x.2.1 i * Real.log (x.2.1 i) - x.2.1 i * Real.log (x.2.2 i) else x.2.1 i - x.2.2 i) x0
    split_ifs with h
    · exact (Real.continuous_mul_log.comp (cont_p i)).continuousAt.sub
        ((cont_p i).continuousAt.mul ((cont_q i).continuousAt.log h))
    · exact ((cont_p i).sub (cont_q i)).continuousAt
  have hLc : ContinuousAt L x0 := by
    refine tendsto_finsetSum _ (fun i _ => ?_)
    show ContinuousAt (fun x : ℝ × (Fin n → ℝ) × (Fin n → ℝ) => if P0 i ≠ 0 then
      x.2.1 i * (Real.log (x.2.1 i) - Real.log (x.2.2 i)) -
        (1 - x.1) * x.2.1 i * (Real.log (x.2.2 i) - Real.log (x.2.1 i)) ^ 2
      else -2 * Real.sqrt (x.2.1 i)) x0
    split_ifs with h
    · have lp := (cont_p i).continuousAt.log (a := x0) h
      have lq := (cont_q i).continuousAt.log (a := x0) (hPQ i h)
      exact ((cont_p i).continuousAt.mul (lp.sub lq)).sub
        (((continuousAt_const.sub continuousAt_fst).mul (cont_p i).continuousAt).mul
          ((lq.sub lp).pow 2))
    · exact (continuous_const.mul (Real.continuous_sqrt.comp (cont_p i))).continuousAt
  have hKL : ∀ i, P0 i * Real.log (P0 i / Q0 i) =
      if Q0 i ≠ 0 then P0 i * Real.log (P0 i) - P0 i * Real.log (Q0 i) else P0 i - Q0 i := by
    intro i
    split_ifs with h
    · by_cases hp0 : P0 i = 0
      · rw [hp0]; simp
      · rw [Real.log_div hp0 h, mul_sub]
    · push Not at h; rw [h, hac0 i h]; simp
  have hH0 : H x0 = ∑ i, P0 i * Real.log (P0 i / Q0 i) :=
    Finset.sum_congr rfl (fun i _ => (hKL i).symm)
  have hL0 : L x0 = ∑ i, P0 i * Real.log (P0 i / Q0 i) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [show x0.1 = 1 from h1, sub_self, zero_mul, sub_zero]
    split_ifs with h
    · rw [Real.log_div h (hPQ i h)]
    · push Not at h
      have h' : x0.2.1 i = 0 := h
      simp [h, h']
  have hgc : ContinuousAt (fun x => min (H x) (L x)) x0 := hHc.min hLc
  refine lsc_of_lower _ hgc.continuousWithinAt ?_ ?_
  · have e0 : ∀ᶠ x in 𝓝[Sset n] x0, x ∈ Sset n := self_mem_nhdsWithin
    have e1 : ∀ᶠ x in 𝓝[Sset n] x0, 1 / 2 < x.1 :=
      nhdsWithin_le_nhds (continuousAt_fst.eventually (lt_mem_nhds (by rw [h1]; norm_num)))
    have e2 : ∀ᶠ x in 𝓝[Sset n] x0, ∀ i, P0 i ≠ 0 → 0 < x.2.1 i ∧ 0 < x.2.2 i ∧
        |(1 - x.1) * (Real.log (x.2.2 i) - Real.log (x.2.1 i))| ≤ 1 := by
      rw [Filter.eventually_all]
      intro i
      by_cases h : P0 i ≠ 0
      · have hp0 : 0 < P0 i := lt_of_le_of_ne (hp.1 i) (Ne.symm h)
        have hq0 : 0 < Q0 i := lt_of_le_of_ne (hq.1 i) (Ne.symm (hPQ i h))
        have c3 : ContinuousAt (fun x : ℝ × (Fin n → ℝ) × (Fin n → ℝ) =>
            (1 - x.1) * (Real.log (x.2.2 i) - Real.log (x.2.1 i))) x0 :=
          (continuousAt_const.sub continuousAt_fst).mul
            (((cont_q i).continuousAt.log hq0.ne').sub ((cont_p i).continuousAt.log hp0.ne'))
        have c3' : (1 - x0.1) * (Real.log (x0.2.2 i) - Real.log (x0.2.1 i)) = 0 := by
          rw [h1]; ring
        have e3 : ∀ᶠ x in 𝓝 x0, |(1 - x.1) * (Real.log (x.2.2 i) - Real.log (x.2.1 i))| ≤ 1 := by
          have := c3.eventually (Metric.closedBall_mem_nhds
            ((1 - x0.1) * (Real.log (x0.2.2 i) - Real.log (x0.2.1 i))) one_pos)
          filter_upwards [this] with x hx
          rw [c3'] at hx
          simpa [Metric.mem_closedBall, Real.dist_eq] using hx
        filter_upwards [nhdsWithin_le_nhds ((cont_p i).continuousAt.eventually (lt_mem_nhds hp0)),
          nhdsWithin_le_nhds ((cont_q i).continuousAt.eventually (lt_mem_nhds hq0)),
          nhdsWithin_le_nhds e3] with x ex1 ex2 ex3
        intro _
        exact ⟨ex1, ex2, ex3⟩
      · filter_upwards with x hx
        exact absurd hx h
    have e3 : ∀ᶠ x in 𝓝[Sset n] x0, ∀ i, Q0 i ≠ 0 → x.2.2 i ≠ 0 := by
      rw [Filter.eventually_all]
      intro i
      by_cases h : Q0 i ≠ 0
      · filter_upwards [nhdsWithin_le_nhds ((cont_q i).continuousAt.eventually_ne h)] with x hx
        exact fun _ => hx
      · filter_upwards with x hx
        exact absurd hx h
    filter_upwards [e0, e1, e2, e3] with x hxS hx1 hx2 hx3
    obtain ⟨hxa, hxp, hxq⟩ := hxS
    simp only [F, renyiDiv]
    by_cases hα : x.1 < 1
    · rw [if_pos hα]
      split_ifs with hov
      · obtain ⟨j, hpj, hqj⟩ := hov
        rw [EReal.coe_le_coe_iff]
        have hP := ps_pos x.1 x.2.1 x.2.2 hxp.1 hxq.1 j hpj hqj
        calc min (H x) (L x) ≤ L x := min_le_right _ _
          _ ≤ (1 - powerSum x.1 x.2.1 x.2.2) / (1 - x.1) :=
            L_le x.1 P0 x.2.1 x.2.2 hxp hxq (by linarith) (by linarith) hx2
          _ ≤ _ := neglog x.1 _ hP (by linarith)
      · exact le_top
    · rw [if_neg hα]
      split_ifs with hac hα1
      · rw [EReal.coe_le_coe_iff]
        exact (min_le_left _ _).trans (H_le_KL P0 Q0 x.2.1 x.2.2 hxp.1 hxq.1 hac hx3)
      · rw [EReal.coe_le_coe_iff]
        have hgt : 1 < x.1 := lt_of_le_of_ne (not_lt.mp hα) (Ne.symm hα1)
        have hJ := jensen x.1 hgt x.2.1 x.2.2 hxp hxq hac
        refine (min_le_left (H x) (L x)).trans
          ((H_le_KL P0 Q0 x.2.1 x.2.2 hxp.1 hxq.1 hac hx3).trans ?_)
        rw [one_div_mul_eq_div, le_div_iff₀ (by linarith), mul_comm]
        exact hJ
      · exact le_top
  · have hac0' : ∀ i, x0.2.2 i = 0 → x0.2.1 i = 0 := hac0
    simp only [F, renyiDiv, show x0.1 = 1 from h1, lt_irrefl, if_false, if_true]
    rw [if_pos hac0', EReal.coe_le_coe_iff, hH0, hL0, min_self]


lemma sum_split (p q : Fin n → ℝ) (hp : p ∈ stdSimplex ℝ (Fin n)) (hq : q ∈ stdSimplex ℝ (Fin n))
    (a : Fin n → ℝ) (i0 : Fin n) (h : ∀ i, i ≠ i0 → p i - q i ≤ a i) : a i0 - 1 ≤ ∑ i, a i := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
  have h1 : ∑ i ∈ Finset.univ.erase i0, (p i - q i) ≤ ∑ i ∈ Finset.univ.erase i0, a i :=
    Finset.sum_le_sum (fun i hi => h i (Finset.ne_of_mem_erase hi))
  have h2 : 0 ≤ ∑ i ∈ Finset.univ.erase i0, p i := Finset.sum_nonneg (fun i _ => hp.1 i)
  have h3 : ∑ i ∈ Finset.univ.erase i0, q i ≤ 1 := by
    rw [← hq.2]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun i _ _ => hq.1 i)
  rw [Finset.sum_sub_distrib] at h1
  linarith

lemma big_term (t L K : ℝ) (ht : 0 < t) (hK : 0 < K) (htK : t < 1 / (2 * K)) (hL : 2 * K < L) :
    K < (1 - Real.exp (-(t * L))) / t := by
  have hLpos : 0 < L := by linarith
  have hu : 0 < t * L := mul_pos ht hLpos
  have he : Real.exp (-(t * L)) ≤ 1 / (1 + t * L) := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp (t * L)])
  have h1 : t * L / (1 + t * L) ≤ 1 - Real.exp (-(t * L)) := by
    have : 1 - 1 / (1 + t * L) = t * L / (1 + t * L) := by field_simp; ring
    linarith
  rw [lt_div_iff₀ ht]
  refine lt_of_lt_of_le ?_ h1
  rw [lt_div_iff₀ (by linarith)]
  rcases le_or_gt (t * L) 1 with h | h
  · have h2 : K * (1 + t * L) ≤ 2 * K := by nlinarith
    have h3 : t * (K * (1 + t * L)) < t * L :=
      calc t * (K * (1 + t * L)) ≤ t * (2 * K) := mul_le_mul_of_nonneg_left h2 ht.le
        _ < t * L := mul_lt_mul_of_pos_left hL ht
    have h4 : K * t * (1 + t * L) = t * (K * (1 + t * L)) := by ring
    linarith
  · have : 2 * K * t < 1 := by
      rw [lt_div_iff₀ (by linarith)] at htK; linarith
    nlinarith


lemma caseC2 (x0 : ℝ × (Fin n → ℝ) × (Fin n → ℝ)) (hx0 : x0 ∈ Sset n) (h1 : x0.1 = 1)
    (hnac : ¬ ∀ i, x0.2.2 i = 0 → x0.2.1 i = 0) :
    LowerSemicontinuousWithinAt F (Sset n) x0 := by
  obtain ⟨ha, hp, hq⟩ := hx0
  apply lsc_of_top
  intro M
  push Not at hnac
  obtain ⟨i0, hq0, hp0⟩ := hnac
  have hp0pos : 0 < x0.2.1 i0 := lt_of_le_of_ne (hp.1 i0) (Ne.symm hp0)
  set c := x0.2.1 i0 / 2 with hc
  have hcpos : 0 < c := by rw [hc]; linarith
  set K := (|M| + 2) / c with hKdef
  have hKpos : 0 < K := by rw [hKdef]; positivity
  have hcK : c * K = |M| + 2 := by rw [hKdef]; field_simp
  set δ := min (1 / 2) (1 / (2 * K)) with hδ
  have hδpos : 0 < δ := by rw [hδ]; positivity
  have e0 : ∀ᶠ x in 𝓝[Sset n] x0, x ∈ Sset n := self_mem_nhdsWithin
  have e1 : ∀ᶠ x in 𝓝[Sset n] x0, x.1 ∈ Ioo (1 - δ) (1 + δ) :=
    nhdsWithin_le_nhds (continuousAt_fst.eventually (Ioo_mem_nhds (by rw [h1]; linarith)
      (by rw [h1]; linarith)))
  have e2 : ∀ᶠ x in 𝓝[Sset n] x0, c < x.2.1 i0 :=
    nhdsWithin_le_nhds ((cont_p i0).continuousAt.eventually (lt_mem_nhds (by rw [hc]; linarith)))
  have e3 : ∀ᶠ x in 𝓝[Sset n] x0, x.2.2 i0 < Real.exp (Real.log c - 2 * K) :=
    nhdsWithin_le_nhds ((cont_q i0).continuousAt.eventually
      (gt_mem_nhds (by show x0.2.2 i0 < _; rw [hq0]; positivity)))
  filter_upwards [e0, e1, e2, e3] with x hxS hx1 hxp0 hxq0
  obtain ⟨hxa, hxp, hxq⟩ := hxS
  have hxa : 0 < x.1 := hxa
  have hpi : 0 < x.2.1 i0 := hcpos.trans hxp0
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  have hδ2 : δ ≤ 1 / (2 * K) := min_le_right _ _
  have hM : M + 1 < c * (2 * K) := by
    have := le_abs_self M; nlinarith
  -- L bound when q > 0
  have hL : ∀ hq' : 0 < x.2.2 i0, 2 * K < Real.log (x.2.1 i0) - Real.log (x.2.2 i0) := by
    intro hq'
    have h1 : Real.log (x.2.2 i0) < Real.log c - 2 * K := by
      rw [Real.log_lt_iff_lt_exp hq']; exact hxq0
    have h2 : Real.log c < Real.log (x.2.1 i0) := Real.log_lt_log hcpos hxp0
    linarith
  simp only [F, renyiDiv]
  by_cases hα : x.1 < 1
  · rw [if_pos hα]
    split_ifs with hov
    · obtain ⟨j, hpj, hqj⟩ := hov
      have hP := ps_pos x.1 x.2.1 x.2.2 hxp.1 hxq.1 j hpj hqj
      rw [EReal.coe_lt_coe_iff]
      refine lt_of_lt_of_le ?_ (neglog x.1 _ hP (by linarith))
      rw [one_sub_ps x.1 _ _ hxp, Finset.sum_div]
      have ht : 0 < 1 - x.1 := by linarith
      have htK : 1 - x.1 < 1 / (2 * K) := by linarith [hx1.1]
      refine lt_of_lt_of_le ?_ (sum_split x.2.1 x.2.2 hxp hxq _ i0
        (fun i _ => tb3 x.1 (x.2.1 i) (x.2.2 i) (hxp.1 i) (hxq.1 i) ht hxa))
      suffices M + 1 < (x.2.1 i0 - x.2.1 i0 ^ x.1 * x.2.2 i0 ^ (1 - x.1)) / (1 - x.1) by linarith
      rcases (hxq.1 i0).eq_or_lt with hz | hqpos
      · rw [← hz, Real.zero_rpow ht.ne', mul_zero, sub_zero]
        have h2K : 2 * K < 1 / (1 - x.1) := by
          rw [lt_div_iff₀ ht]; rw [lt_div_iff₀ (by positivity)] at htK; linarith
        have : c * (2 * K) < x.2.1 i0 / (1 - x.1) := by
          rw [div_eq_mul_one_div]
          exact mul_lt_mul hxp0 h2K.le (by positivity) hpi.le
        linarith
      · set L := Real.log (x.2.1 i0) - Real.log (x.2.2 i0)
        have hT : x.2.1 i0 ^ x.1 * x.2.2 i0 ^ (1 - x.1) =
            x.2.1 i0 * Real.exp (-((1 - x.1) * L)) := by
          rw [Real.rpow_def_of_pos hpi, Real.rpow_def_of_pos hqpos, ← Real.exp_add]
          conv_rhs => rw [← Real.exp_log hpi, ← Real.exp_add]
          congr 1
          simp only [L, Real.log_exp]
          ring
        have hbig := big_term (1 - x.1) L K ht hKpos htK (hL hqpos)
        rw [hT, show x.2.1 i0 - x.2.1 i0 * Real.exp (-((1 - x.1) * L)) =
          x.2.1 i0 * (1 - Real.exp (-((1 - x.1) * L))) by ring, mul_div_assoc]
        have : c * K < x.2.1 i0 * ((1 - Real.exp (-((1 - x.1) * L))) / (1 - x.1)) :=
          mul_lt_mul hxp0 hbig.le hKpos hpi.le
        nlinarith [le_abs_self M]
    · exact EReal.coe_lt_top M
  · rw [if_neg hα]
    split_ifs with hac hα1
    · rw [EReal.coe_lt_coe_iff]
      have hqpos : 0 < x.2.2 i0 :=
        lt_of_le_of_ne (hxq.1 i0) (fun h => hpi.ne' (hac i0 h.symm))
      refine lt_of_lt_of_le ?_ (sum_split x.2.1 x.2.2 hxp hxq _ i0
        (fun i _ => kb1 (x.2.1 i) (x.2.2 i) (hxp.1 i) (hxq.1 i) (hac i)))
      rw [Real.log_div hpi.ne' hqpos.ne']
      have := hL hqpos
      have : c * (2 * K) < x.2.1 i0 * (Real.log (x.2.1 i0) - Real.log (x.2.2 i0)) :=
        mul_lt_mul hxp0 this.le (by positivity) hpi.le
      linarith
    · rw [EReal.coe_lt_coe_iff]
      have hgt : 1 < x.1 := lt_of_le_of_ne (not_lt.mp hα) (Ne.symm hα1)
      have hJ := jensen x.1 hgt x.2.1 x.2.2 hxp hxq hac
      have hqpos : 0 < x.2.2 i0 :=
        lt_of_le_of_ne (hxq.1 i0) (fun h => hpi.ne' (hac i0 h.symm))
      have hKL : M < ∑ i, x.2.1 i * Real.log (x.2.1 i / x.2.2 i) := by
        refine lt_of_lt_of_le ?_ (sum_split x.2.1 x.2.2 hxp hxq _ i0
          (fun i _ => kb1 (x.2.1 i) (x.2.2 i) (hxp.1 i) (hxq.1 i) (hac i)))
        rw [Real.log_div hpi.ne' hqpos.ne']
        have := hL hqpos
        have : c * (2 * K) < x.2.1 i0 * (Real.log (x.2.1 i0) - Real.log (x.2.2 i0)) :=
          mul_lt_mul hxp0 this.le (by positivity) hpi.le
        linarith
      refine lt_of_lt_of_le hKL ?_
      rw [one_div_mul_eq_div, le_div_iff₀ (by linarith), mul_comm]
      exact hJ
    · exact EReal.coe_lt_top M

end R460

open R460 OMA.S_mo_460574 in
theorem R460.mainT : ∀ n : ℕ,
    LowerSemicontinuousOn
      (fun x : ℝ × (Fin n → ℝ) × (Fin n → ℝ) => renyiDiv x.1 x.2.1 x.2.2)
      (Set.Ioi (0 : ℝ) ×ˢ (stdSimplex ℝ (Fin n) ×ˢ stdSimplex ℝ (Fin n))) := by
  intro n x0 hx0
  rcases lt_trichotomy x0.1 1 with h | h | h
  · exact caseA x0 hx0 h
  · by_cases hac : ∀ i, x0.2.2 i = 0 → x0.2.1 i = 0
    · exact caseC1 x0 hx0 h hac
    · exact caseC2 x0 hx0 h hac
  · exact caseB x0 hx0 h

theorem OMA.solution : type_of% @OMA.S_mo_460574.main := R460.mainT
