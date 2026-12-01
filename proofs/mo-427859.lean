import OMAStatements.S_mo_427859
import Mathlib

/-!
Proof for mo-427859. The argument works in any dimension.
1. Since the convex hull of S contains the disk of radius 1/sqrt 2, every closed quarter of the
   unit circle meets S: for each unit u some z in S has Re(z conj u) >= 1/sqrt 2.
2. Hence for all complex a, b some z in S has Re(a z + b z^2) <= 0 (rotate so that b z^2 has
   positive real coefficient; the arc of the circle where the quadratic part is nonpositive has
   length at least a quarter turn, and its centre is given explicitly).
3. With y = B v and u = v - z y, positivity of I + z B + conj z B* at u gives
   |v|^2 - |B v|^2 + 2 Re(a z + b z^2) >= 0 with a = (y, B y), b = -(v, B y); choose z by step 2.
-/

open Complex ComplexConjugate Matrix
open scoped ComplexOrder

namespace MO427859

lemma alg (p1 B0 R s x Y : ℝ) (hB : 0 ≤ B0) (hR : 0 < R) (hR2 : R ^ 2 = p1 ^ 2 + 8 * B0 ^ 2)
    (hs : 0 ≤ s) (hs2 : s ^ 2 = p1 ^ 2 + 4 * B0 ^ 2) (hxy : x ^ 2 + Y ^ 2 = 1)
    (h : s + p1 * x ≤ R * Y) : 0 ≤ Y ∧ B0 * (2 * x ^ 2 - 1) + p1 * x ≤ 0 := by
  have hx1 : x ^ 2 ≤ 1 := by nlinarith [sq_nonneg Y]
  have hpx : (p1 * x) ^ 2 ≤ s ^ 2 := by
    rw [hs2, mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left hx1 (sq_nonneg p1), sq_nonneg B0]
  have h0 : 0 ≤ s + p1 * x := by
    have := (abs_le_of_sq_le_sq' hpx hs).1
    linarith
  have hY : 0 ≤ Y := by
    by_contra hneg
    push Not at hneg
    nlinarith [mul_neg_of_pos_of_neg hR hneg]
  have hsq : (s + p1 * x) ^ 2 ≤ R ^ 2 * Y ^ 2 := by
    have := mul_le_mul h h h0 (by linarith)
    nlinarith
  have hY2 : Y ^ 2 = 1 - x ^ 2 := by linarith
  have e1 : s ^ 2 * x ^ 2 = (p1 ^ 2 + 4 * B0 ^ 2) * x ^ 2 := by rw [hs2]
  have hh : 2 * s ^ 2 * x ^ 2 + 2 * s * p1 * x - 4 * B0 ^ 2 ≤ 0 := by
    rw [hY2, hR2] at hsq
    nlinarith [hsq, hs2, e1]
  have hs2B : 2 * B0 ≤ s := by nlinarith [sq_nonneg p1]
  have key : 2 * s * (B0 * (2 * x ^ 2 - 1) + p1 * x) ≤ 0 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hs2B) (add_nonneg (mul_nonneg hs (sq_nonneg x)) hB)]
  refine ⟨hY, ?_⟩
  rcases hs.lt_or_eq with hpos | hzero
  · by_contra hc
    push Not at hc
    nlinarith [mul_pos (mul_pos two_pos hpos) hc]
  · subst hzero
    have hp : p1 = 0 := by nlinarith [sq_nonneg p1, sq_nonneg B0]
    have hb : B0 = 0 := by nlinarith [sq_nonneg p1, sq_nonneg B0]
    subst hp; subst hb; simp

lemma arc (S : Set ℂ) (hdisk : {z : ℂ | ‖z‖ ≤ 1 / Real.sqrt 2} ⊆ convexHull ℝ S) (u : ℂ)
    (hu : ‖u‖ = 1) : ∃ z ∈ S, 1 / Real.sqrt 2 ≤ (z * conj u).re := by
  by_contra hcon
  push Not at hcon
  have hconv : Convex ℝ {w : ℂ | (w * conj u).re < 1 / Real.sqrt 2} := by
    intro p hp q hq α β hα hβ hαβ
    simp only [Set.mem_ofPred_eq] at hp hq ⊢
    have e : ((α • p + β • q) * conj u).re = α * (p * conj u).re + β * (q * conj u).re := by
      simp only [Complex.real_smul, add_mul, Complex.add_re, mul_assoc, Complex.re_ofReal_mul]
    rw [e]
    rcases hα.eq_or_lt with h0 | hpos
    · subst h0
      have : β = 1 := by linarith
      subst this; linarith
    · have hc : 1 / Real.sqrt 2 = α * (1 / Real.sqrt 2) + β * (1 / Real.sqrt 2) := by
        rw [← add_mul, hαβ, one_mul]
      nlinarith [mul_pos hpos (sub_pos.2 hp), mul_nonneg hβ (sub_nonneg.2 hq.le)]
  have hsub : convexHull ℝ S ⊆ {w : ℂ | (w * conj u).re < 1 / Real.sqrt 2} :=
    convexHull_min (fun z hz => hcon z hz) hconv
  have hmem : ((1 / Real.sqrt 2 : ℝ) : ℂ) * u ∈ {z : ℂ | ‖z‖ ≤ 1 / Real.sqrt 2} := by
    simp only [Set.mem_ofPred_eq, norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity)]
  have h2 := hsub (hdisk hmem)
  simp only [Set.mem_ofPred_eq] at h2
  rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu] at h2
  simp at h2
  have h22 := Real.mul_self_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hp2 : 0 < Real.sqrt 2 := by positivity
  field_simp at h2
  nlinarith

lemma core (S : Set ℂ) (hcircle : S ⊆ {z : ℂ | ‖z‖ = 1})
    (hdisk : {z : ℂ | ‖z‖ ≤ 1 / Real.sqrt 2} ⊆ convexHull ℝ S) (a b : ℂ) :
    ∃ z ∈ S, (a * z + b * z ^ 2).re ≤ 0 := by
  obtain ⟨ω, hω⟩ : ∃ ω : ℂ, ω = Complex.exp (((-(Complex.arg b / 2) : ℝ) : ℂ) * Complex.I) :=
    ⟨_, rfl⟩
  have hω1 : ‖ω‖ = 1 := by rw [hω]; exact Complex.norm_exp_ofReal_mul_I _
  have hωω : ω * conj ω = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hω1]; simp
  have hbω : b * ω ^ 2 = (‖b‖ : ℂ) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I b]
    rw [hω, sq, mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    have : (Complex.arg b : ℂ) * Complex.I + ((((-(Complex.arg b / 2) : ℝ) : ℂ) * Complex.I) +
        (((-(Complex.arg b / 2) : ℝ) : ℂ) * Complex.I)) = 0 := by push_cast; ring
    rw [this, Complex.exp_zero, mul_one]
  obtain ⟨p1, hp1⟩ : ∃ p1 : ℝ, p1 = (a * ω).re := ⟨_, rfl⟩
  obtain ⟨p2, hp2⟩ : ∃ p2 : ℝ, p2 = (a * ω).im := ⟨_, rfl⟩
  obtain ⟨B0, hB0⟩ : ∃ B0 : ℝ, B0 = ‖b‖ := ⟨_, rfl⟩
  have hB0n : 0 ≤ B0 := by rw [hB0]; exact norm_nonneg _
  obtain ⟨σ, hσ2, hσp⟩ : ∃ σ : ℝ, σ ^ 2 = 1 ∧ 0 ≤ σ * p2 := by
    rcases le_total 0 p2 with h | h
    · exact ⟨1, by norm_num, by linarith⟩
    · exact ⟨-1, by norm_num, by linarith⟩
  have reduce : ∀ uw : ℂ, ‖uw‖ = 1 → ∃ z ∈ S, ∃ x y : ℝ, x ^ 2 + y ^ 2 = 1 ∧
      1 / Real.sqrt 2 ≤ x * uw.re + y * uw.im ∧
      (a * z + b * z ^ 2).re = B0 * (x ^ 2 - y ^ 2) + p1 * x - p2 * y := by
    intro uw huw
    obtain ⟨z, hzS, hz⟩ := arc S hdisk (ω * uw) (by rw [norm_mul, hω1, huw, one_mul])
    have hz1 : ‖z‖ = 1 := hcircle hzS
    obtain ⟨w, hw⟩ : ∃ w : ℂ, w = z * conj ω := ⟨_, rfl⟩
    have hzw : z = ω * w := by rw [hw]; linear_combination (-z) * hωω
    have hw1 : ‖w‖ = 1 := by rw [hw, norm_mul, Complex.norm_conj, hz1, hω1, one_mul]
    refine ⟨z, hzS, w.re, w.im, ?_, ?_, ?_⟩
    · have := Complex.normSq_eq_norm_sq w
      rw [hw1, Complex.normSq_apply] at this
      nlinarith
    · have e : z * conj (ω * uw) = w * conj uw := by rw [hw, map_mul]; ring
      rw [e] at hz
      simpa [Complex.mul_re, Complex.conj_re, Complex.conj_im] using hz
    · rw [hzw]
      have : a * (ω * w) + b * (ω * w) ^ 2 = (a * ω) * w + (B0 : ℂ) * w ^ 2 := by
        rw [hB0, ← hbω]; ring
      rw [this, hp1, hp2]
      simp only [Complex.add_re, Complex.mul_re, sq, Complex.ofReal_re, Complex.ofReal_im]
      ring
  by_cases hR0 : p1 ^ 2 + 8 * B0 ^ 2 = 0
  · have hp : p1 = 0 := by nlinarith [sq_nonneg p1, sq_nonneg B0]
    have hb : B0 = 0 := by nlinarith [sq_nonneg p1, sq_nonneg B0]
    have hn : ‖(σ : ℂ) * Complex.I‖ = 1 := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have : |σ| ^ 2 = 1 := by rw [sq_abs]; exact hσ2
      nlinarith [abs_nonneg σ]
    obtain ⟨z, hzS, x, y, hxy, hu, hre⟩ := reduce _ hn
    refine ⟨z, hzS, ?_⟩
    rw [hre, hp, hb]
    simp at hu
    have hpos : 0 < (Real.sqrt 2)⁻¹ := by positivity
    nlinarith [mul_nonneg hσp (le_of_lt (lt_of_lt_of_le hpos hu))]
  · have hRpos' : 0 < p1 ^ 2 + 8 * B0 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hR0)
    have hspos' : 0 < p1 ^ 2 + 4 * B0 ^ 2 := by nlinarith [sq_nonneg p1, sq_nonneg B0]
    obtain ⟨R, hR⟩ : ∃ R : ℝ, R = Real.sqrt (p1 ^ 2 + 8 * B0 ^ 2) := ⟨_, rfl⟩
    obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt (p1 ^ 2 + 4 * B0 ^ 2) := ⟨_, rfl⟩
    have hRp : 0 < R := by rw [hR]; exact Real.sqrt_pos.2 hRpos'
    have hsp : 0 < s := by rw [hs]; exact Real.sqrt_pos.2 hspos'
    have hR2 : R ^ 2 = p1 ^ 2 + 8 * B0 ^ 2 := by rw [hR]; exact Real.sq_sqrt hRpos'.le
    have hs2 : s ^ 2 = p1 ^ 2 + 4 * B0 ^ 2 := by rw [hs]; exact Real.sq_sqrt hspos'.le
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hq2 : 0 < Real.sqrt 2 := by positivity
    have hN : 0 < Real.sqrt 2 * s := mul_pos hq2 hsp
    obtain ⟨uw, huw⟩ : ∃ uw : ℂ, uw = ⟨-p1 / (Real.sqrt 2 * s), σ * R / (Real.sqrt 2 * s)⟩ :=
      ⟨_, rfl⟩
    have hn : ‖uw‖ = 1 := by
      have hsq : Complex.normSq uw = 1 := by
        rw [huw, Complex.normSq_mk, div_mul_div_comm, div_mul_div_comm, ← add_div,
          div_eq_one_iff_eq (by positivity)]
        have : σ * R * (σ * R) = σ ^ 2 * R ^ 2 := by ring
        rw [this, hσ2, hR2]
        nlinarith [hs2, h2]
      have := Complex.normSq_eq_norm_sq uw
      rw [hsq] at this
      nlinarith [norm_nonneg uw]
    obtain ⟨z, hzS, x, y, hxy, hu, hre⟩ := reduce _ hn
    refine ⟨z, hzS, ?_⟩
    rw [hre]
    rw [huw] at hu
    simp only at hu
    have hu' : s + p1 * x ≤ R * (σ * y) := by
      have e : x * (-p1 / (Real.sqrt 2 * s)) + y * (σ * R / (Real.sqrt 2 * s)) =
          (-p1 * x + σ * R * y) / (Real.sqrt 2 * s) := by ring
      rw [e, div_le_div_iff₀ hq2 hN, one_mul] at hu
      nlinarith [h2]
    have hxy' : x ^ 2 + (σ * y) ^ 2 = 1 := by rw [mul_pow, hσ2, one_mul]; exact hxy
    obtain ⟨hY, hg⟩ := alg p1 B0 R s x (σ * y) hB0n hRp hR2 hsp.le hs2 hxy' hu'
    have e2 : p2 * y = (σ * p2) * (σ * y) := by linear_combination (-(p2 * y)) * hσ2
    have hy2 : y ^ 2 = 1 - x ^ 2 := by linarith
    rw [e2, hy2]
    nlinarith [mul_nonneg hσp hY]


lemma normsum (v : Fin 2 → ℂ) : (star v ⬝ᵥ v).re = ∑ i : Fin 2, ‖v i‖ ^ 2 := by
  simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, Complex.add_re, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.sq_norm, Complex.normSq_apply]
  ring

theorem mainProof : ∀ (S : Set ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ)
    (hS : IsCompact S) (hcircle : S ⊆ {z : ℂ | ‖z‖ = 1})
    (hdisk : {z : ℂ | ‖z‖ ≤ 1 / Real.sqrt 2} ⊆ convexHull ℝ S)
    (hpos : ∀ z ∈ S, ((1 : Matrix (Fin 2) (Fin 2) ℂ) + z • B +
      (star z) • B.conjTranspose).PosSemidef),
    ∀ v : Fin 2 → ℂ, (∑ i : Fin 2, ‖(B.mulVec v) i‖ ^ 2) ≤
      ∑ i : Fin 2, ‖v i‖ ^ 2 := by
  intro S B _ hcircle hdisk hpos v
  obtain ⟨z, hzS, hz⟩ := core S hcircle hdisk (star (B *ᵥ v) ⬝ᵥ (B *ᵥ (B *ᵥ v)))
    (-(star v ⬝ᵥ (B *ᵥ (B *ᵥ v))))
  have hz1 : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hcircle hzS]; simp
  have hQ := (hpos z hzS).dotProduct_mulVec_nonneg (v - z • (B *ᵥ v))
  have hE : (z * star z - 1) * (-(star (B *ᵥ v) ⬝ᵥ (B *ᵥ v)) +
      z * (star (B *ᵥ v) ⬝ᵥ (B *ᵥ (B *ᵥ v))) +
      star z * (star (B *ᵥ (B *ᵥ v)) ⬝ᵥ (B *ᵥ v))) = 0 := by rw [hz1]; ring
  have key : star (v - z • (B *ᵥ v)) ⬝ᵥ (((1 : Matrix (Fin 2) (Fin 2) ℂ) + z • B +
      (star z) • B.conjTranspose) *ᵥ (v - z • (B *ᵥ v))) =
      star v ⬝ᵥ v - star (B *ᵥ v) ⬝ᵥ (B *ᵥ v) +
      ((star (B *ᵥ v) ⬝ᵥ (B *ᵥ (B *ᵥ v))) * z + (-(star v ⬝ᵥ (B *ᵥ (B *ᵥ v)))) * z ^ 2) +
      star ((star (B *ᵥ v) ⬝ᵥ (B *ᵥ (B *ᵥ v))) * z +
        (-(star v ⬝ᵥ (B *ᵥ (B *ᵥ v)))) * z ^ 2) := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.conjTranspose_apply, Pi.sub_apply, Pi.smul_apply, Pi.star_apply,
      smul_eq_mul, star_sub, star_add, star_mul', star_neg, star_star, star_pow, Fin.isValue] at hE ⊢
    have h10 : ((1 : Fin 2) = 0) ↔ False := by decide
    have h01 : ((0 : Fin 2) = 1) ↔ False := by decide
    simp only [Fin.isValue, h10, h01, if_true, if_false] at hE ⊢
    linear_combination hE
  rw [key] at hQ
  have hre := (Complex.le_def.1 hQ).1
  simp only [Complex.zero_re, Complex.add_re, Complex.sub_re, Complex.star_def,
    Complex.conj_re] at hre
  rw [normsum, normsum] at hre
  rw [Complex.add_re] at hz
  linarith

end MO427859

theorem OMA.solution : type_of% @OMA.S_mo_427859.main := MO427859.mainProof
