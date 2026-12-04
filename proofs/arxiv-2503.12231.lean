import OMAStatements.S_arxiv_2503_12231
import Mathlib

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_12231.main := by
  intro φ c α₁ α₂ hode x
  set ψ := SchwartzMap.derivCLM ℝ ℂ φ with hψdef
  have hψ : ∀ y, ψ y = deriv φ y := by
    intro y
    rw [hψdef, SchwartzMap.derivCLM_apply]
  have hfun : (ψ : ℝ → ℂ) = deriv φ := funext hψ
  have hdψ : ∀ y, deriv ψ y = deriv (deriv φ) y := by
    intro y
    rw [hfun]
  set g : ℝ → ℂ := fun y => (c ^ 2 - α₁) * ψ y - α₂ / 3 * ψ y ^ 3 with hg
  have hg0 : ∀ y, HasDerivAt g 0 y := by
    intro y
    have h1 := (ψ.differentiableAt (x := y)).hasDerivAt
    have h := (h1.const_mul ((c : ℂ) ^ 2 - α₁)).sub ((h1.pow 3).const_mul (α₂ / 3))
    have hval : (c ^ 2 - α₁) * deriv ψ y - α₂ / 3 * ((3 : ℕ) * ψ y ^ (3 - 1) * deriv ψ y) = 0 := by
      rw [hψ y, hdψ y]
      norm_num
      linear_combination (hode y)
    exact h.congr_deriv hval
  have hconst : ∀ y, g y = g x := fun y =>
    is_const_of_deriv_eq_zero (fun z => (hg0 z).differentiableAt) (fun z => (hg0 z).deriv) y x
  have hlim : Tendsto g atTop (𝓝 0) := by
    have hψt : Tendsto (ψ : ℝ → ℂ) atTop (𝓝 0) :=
      (SchwartzMap.tendsto_cocompact ψ).mono_left atTop_le_cocompact
    have := (hψt.const_mul ((c : ℂ) ^ 2 - α₁)).sub ((hψt.pow 3).const_mul (α₂ / 3))
    simpa using this
  have hgx : g x = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun y => (hconst y).symm) hlim
  simpa [hg, hψ] using hgx
