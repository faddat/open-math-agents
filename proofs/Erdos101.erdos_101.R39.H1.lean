import OMAReductions.R_Erdos101_erdos_101_R39
import Mathlib

open EuclideanGeometry
open scoped Classical

namespace OMAProofR39

lemma lm (p q : ℝ²) (t : ℝ) (i : Fin 2) :
    (AffineMap.lineMap p q t : ℝ²) i = p i + t * (q i - p i) := by
  simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma Npos (p q : ℝ²) (h : p ≠ q) : 0 < (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 := by
  rcases (eq_or_ne (q 0 - p 0) 0) with h0 | h0
  · have h1 : q 1 - p 1 ≠ 0 := by
      intro h1
      apply h
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue]; linarith
      · simp only [Fin.mk_one, Fin.isValue]; linarith
    positivity
  · positivity

lemma det_ne (o u v : ℝ²) (huv : u ≠ v) (ho : o ∉ line[ℝ, u, v]) :
    (u 0 - o 0) * (v 1 - u 1) - (u 1 - o 1) * (v 0 - u 0) ≠ 0 := by
  intro hc
  apply ho
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  have hN := Npos u v huv
  refine ⟨((o 0 - u 0) * (v 0 - u 0) + (o 1 - u 1) * (v 1 - u 1)) /
    ((v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2), ?_⟩
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, lm]
    field_simp
    linear_combination (v 1 - u 1) * hc
  · simp only [Fin.mk_one, Fin.isValue, lm]
    field_simp
    linear_combination -(v 0 - u 0) * hc

lemma rel (o p q : ℝ²) (h : q ∈ line[ℝ, o, p]) :
    (q 0 - o 0) * (p 1 - o 1) - (q 1 - o 1) * (p 0 - o 0) = 0 := by
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h
  simp only [lm]
  ring

lemma alg (A B C D r0 r1 r2 r3 s0 s1 s2 s3 : ℝ) (hK : A * D - B * C ≠ 0)
    (h0 : A + B * r0 + C * s0 + D * r0 * s0 = 0) (h1 : A + B * r1 + C * s1 + D * r1 * s1 = 0)
    (h2 : A + B * r2 + C * s2 + D * r2 * s2 = 0) (h3 : A + B * r3 + C * s3 + D * r3 * s3 = 0) :
    ((r2 - r0) * (r3 - r1)) * ((s2 - s1) * (s3 - s0)) =
      ((r2 - r1) * (r3 - r0)) * ((s2 - s0) * (s3 - s1)) := by
  set K := A * D - B * C with hKdef
  have hne : ∀ r s : ℝ, A + B * r + C * s + D * r * s = 0 → C + D * r ≠ 0 := by
    intro r s h he
    apply hK
    have h' : A + B * r = 0 := by linear_combination h - s * he
    linear_combination D * h' - B * he
  have e0 := hne r0 s0 h0
  have e1 := hne r1 s1 h1
  have e2 := hne r2 s2 h2
  have e3 := hne r3 s3 h3
  have X : ∀ ri si rj sj : ℝ, A + B * ri + C * si + D * ri * si = 0 →
      A + B * rj + C * sj + D * rj * sj = 0 →
      (si - sj) * (C + D * ri) * (C + D * rj) = K * (ri - rj) := by
    intro ri si rj sj hi hj
    rw [hKdef]
    linear_combination (C + D * rj) * hi - (C + D * ri) * hj
  have h21 := X r2 s2 r1 s1 h2 h1
  have h30 := X r3 s3 r0 s0 h3 h0
  have h20 := X r2 s2 r0 s0 h2 h0
  have h31 := X r3 s3 r1 s1 h3 h1
  have hE : (C + D * r0) * (C + D * r1) * (C + D * r2) * (C + D * r3) ≠ 0 := by
    apply mul_ne_zero (mul_ne_zero (mul_ne_zero e0 e1) e2) e3
  apply mul_right_cancel₀ hE
  linear_combination (r2 - r0) * (r3 - r1) *
      ((s2 - s1) * (C + D * r2) * (C + D * r1) * h30 + K * (r3 - r0) * h21) -
    (r2 - r1) * (r3 - r0) *
      ((s2 - s0) * (C + D * r2) * (C + D * r0) * h31 + K * (r3 - r1) * h20)

theorem part1 : ∀ (o u v u' v' p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ : ℝ²) (r₀ r₁ r₂ r₃ s₀ s₁ s₂ s₃ : ℝ),
    u ≠ v → u' ≠ v' →
    o ∉ line[ℝ, u, v] → o ∉ line[ℝ, u', v'] →
    p₀ = AffineMap.lineMap u v r₀ →
    p₁ = AffineMap.lineMap u v r₁ →
    p₂ = AffineMap.lineMap u v r₂ →
    p₃ = AffineMap.lineMap u v r₃ →
    q₀ = AffineMap.lineMap u' v' s₀ →
    q₁ = AffineMap.lineMap u' v' s₁ →
    q₂ = AffineMap.lineMap u' v' s₂ →
    q₃ = AffineMap.lineMap u' v' s₃ →
    q₀ ≠ o → q₁ ≠ o → q₂ ≠ o → q₃ ≠ o →
    q₀ ∈ line[ℝ, o, p₀] → q₁ ∈ line[ℝ, o, p₁] →
    q₂ ∈ line[ℝ, o, p₂] → q₃ ∈ line[ℝ, o, p₃] →
    ((r₂ - r₀) * (r₃ - r₁)) * ((s₂ - s₁) * (s₃ - s₀)) =
      ((r₂ - r₁) * (r₃ - r₀)) * ((s₂ - s₀) * (s₃ - s₁)) := by
  intro o u v u' v' p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ r₀ r₁ r₂ r₃ s₀ s₁ s₂ s₃ huv huv' ho ho'
    hp0 hp1 hp2 hp3 hq0 hq1 hq2 hq3 _ _ _ _ hm0 hm1 hm2 hm3
  have c := det_ne o u v huv ho
  have c' := det_ne o u' v' huv' ho'
  have g : ∀ (p q : ℝ²) (r s : ℝ), p = AffineMap.lineMap u v r → q = AffineMap.lineMap u' v' s →
      q ∈ line[ℝ, o, p] →
      ((u' 0 - o 0) * (u 1 - o 1) - (u' 1 - o 1) * (u 0 - o 0)) +
        ((u' 0 - o 0) * (v 1 - u 1) - (u' 1 - o 1) * (v 0 - u 0)) * r +
        ((v' 0 - u' 0) * (u 1 - o 1) - (v' 1 - u' 1) * (u 0 - o 0)) * s +
        ((v' 0 - u' 0) * (v 1 - u 1) - (v' 1 - u' 1) * (v 0 - u 0)) * r * s = 0 := by
    intro p q r s hp hq hm
    have h := rel o p q hm
    subst hp hq
    simp only [lm] at h
    linear_combination h
  refine alg _ _ _ _ _ _ _ _ _ _ _ _ ?_ (g _ _ _ _ hp0 hq0 hm0) (g _ _ _ _ hp1 hq1 hm1)
    (g _ _ _ _ hp2 hq2 hm2) (g _ _ _ _ hp3 hq3 hm3)
  have hprod := mul_ne_zero c c'
  intro hz
  apply hprod
  linear_combination hz


def D (x y o : ℝ²) : ℝ := (x 0 - o 0) * (y 1 - o 1) - (x 1 - o 1) * (y 0 - o 0)

lemma per_line (S : Finset ℝ²) (L : AffineSubspace ℝ ℝ²)
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    ∃ (a0 a1 a2 a3 : ℝ²) (χ : ℝ), S.filter (fun p => p ∈ L) = {a0, a1, a2, a3} ∧ 1 < χ ∧
      ∀ o : ℝ², o ∉ L → D a2 a1 o * D a3 a0 o ≠ 0 ∧
        D a2 a0 o * D a3 a1 o = χ * (D a2 a1 o * D a3 a0 o) := by
  unfold linesWithPointsFor at hL
  simp only [Set.mem_ofPred_eq] at hL
  obtain ⟨⟨p, hp, q, hq, hpq, rfl⟩, hcard⟩ := hL
  set F := S.filter (fun x => x ∈ line[ℝ, p, q]) with hFdef
  have hFc : F.card = 4 := by
    rw [← hcard, ← Set.ncard_coe_finset]
    congr 1
    ext x
    simp [F, and_comm]
  let f : ℝ² → ℝ := fun x => (x 0 - p 0) * (q 0 - p 0) + (x 1 - p 1) * (q 1 - p 1)
  have hN := Npos p q hpq
  have hpar : ∀ x ∈ F, ∃ t, AffineMap.lineMap p q t = x := fun x hx =>
    mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp hx).2
  have hf : ∀ t, f (AffineMap.lineMap p q t) = t * ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2) := by
    intro t
    simp only [f, lm]
    ring
  have hinj : Set.InjOn f F := by
    intro x hx y hy hxy
    obtain ⟨t, rfl⟩ := hpar x hx
    obtain ⟨s, rfl⟩ := hpar y hy
    rw [hf, hf] at hxy
    have : t = s := mul_right_cancel₀ hN.ne' hxy
    rw [this]
  have hT : (F.image f).card = 4 := by rw [Finset.card_image_of_injOn hinj, hFc]
  set e := (F.image f).orderEmbOfFin hT
  have hmem : ∀ i : Fin 4, ∃ x ∈ F, f x = e i := fun i =>
    Finset.mem_image.mp (Finset.orderEmbOfFin_mem _ hT i)
  choose g hgF hgf using hmem
  have hτ' : ∀ i, ∃ t, AffineMap.lineMap p q t = g i := fun i => hpar _ (hgF i)
  choose τ hτ using hτ'
  have he : ∀ i, e i = τ i * ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2) := fun i => by
    rw [← hgf i, ← hτ i, hf]
  have hlt : ∀ i j : Fin 4, i < j → τ i < τ j := by
    intro i j hij
    have := e.strictMono hij
    rw [he, he] at this
    exact lt_of_mul_lt_mul_right this hN.le
  have h01 := hlt 0 1 (by decide)
  have h12 := hlt 1 2 (by decide)
  have h23 := hlt 2 3 (by decide)
  have hginj : Function.Injective g := by
    intro i j hij
    have : e i = e j := by rw [← hgf i, ← hgf j, hij]
    exact e.injective this
  have hden : 0 < (τ 1 - τ 2) * (τ 0 - τ 3) := by
    nlinarith [mul_pos (sub_pos.2 h12) (sub_pos.2 (h01.trans (h12.trans h23)))]
  refine ⟨g 0, g 1, g 2, g 3, ((τ 0 - τ 2) * (τ 1 - τ 3)) / ((τ 1 - τ 2) * (τ 0 - τ 3)),
    ?_, ?_, ?_⟩
  · have hsub : ({g 0, g 1, g 2, g 3} : Finset ℝ²) ⊆ F := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> exact hgF _
    have hc4 : ({g 0, g 1, g 2, g 3} : Finset ℝ²).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hginj.eq_iff]),
        Finset.card_insert_of_notMem (by simp [hginj.eq_iff]),
        Finset.card_pair (by simp [hginj.eq_iff])]
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hFc, hc4])).symm
  · rw [lt_div_iff₀ hden]
    nlinarith [mul_pos (sub_pos.2 h01) (sub_pos.2 h23)]
  · intro o ho
    have c := det_ne o p q hpq ho
    have hD : ∀ i j, D (g i) (g j) o = (τ j - τ i) *
        ((p 0 - o 0) * (q 1 - p 1) - (p 1 - o 1) * (q 0 - p 0)) := by
      intro i j
      rw [← hτ i, ← hτ j]
      simp only [D, lm]
      ring
    rw [hD, hD, hD, hD]
    have hne : (τ 1 - τ 2) * (τ 0 - τ 3) ≠ 0 := hden.ne'
    refine ⟨?_, ?_⟩
    · have : (τ 1 - τ 2) * ((p 0 - o 0) * (q 1 - p 1) - (p 1 - o 1) * (q 0 - p 0)) *
          ((τ 0 - τ 3) * ((p 0 - o 0) * (q 1 - p 1) - (p 1 - o 1) * (q 0 - p 0))) =
          ((τ 1 - τ 2) * (τ 0 - τ 3)) *
          ((p 0 - o 0) * (q 1 - p 1) - (p 1 - o 1) * (q 0 - p 0)) ^ 2 := by ring
      rw [this]
      exact mul_ne_zero hne (pow_ne_zero 2 c)
    · rw [div_mul_eq_mul_div, eq_div_iff hne]
      ring

end OMAProofR39

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R39.H1 := by
  refine ⟨OMAProofR39.part1, ?_⟩
  intro S B hB
  have := fun L (hL : L ∈ B) => OMAProofR39.per_line S L (hB L hL)
  choose! a0 a1 a2 a3 χ h using this
  exact ⟨a0, a1, a2, a3, χ, h⟩
