import Mathlib

/-!
# Power series with matrix coefficients

Source: https://mathoverflow.net/questions/208366
Credit: @faddat

The question: Let `A(t) ∈ SL_r(ℂ((t)))` be a formal power series with matrix coefficients, and let
`B(t) ∈ SL_r(ℂ[t])` and `C(t) ∈ SL_r(ℂ[[t]])` be such that
`A(t) = B(1/t) (ᵗA(-t)⁻¹) C(t)`.
First question asked: Is it true that we must have `(ᵗC(-t)⁻¹) C(t) = 1` and
`B(1/t) (ᵗB(-1/t)⁻¹) = 1`?

This file states the asked claim for all `r` and all such `A`, `B`, `C`.

Formalisation choices.
* `ℂ((t))` is `LaurentSeries ℂ`, `ℂ[t]` is `Polynomial ℂ`, `ℂ[[t]]` is `PowerSeries ℂ`; an element
  of `SL_r` is an `r × r` matrix (indexed by `Fin r`) with determinant `1`.
* `ᵗM` is the transpose and `M⁻¹` the matrix inverse (all matrices inverted here have determinant
  `1`, so this is the genuine inverse).
* `A(-t)` is obtained by applying to each entry the substitution `t ↦ -t`, defined below as
  `negSubst`: it multiplies the coefficient of `t ^ n` by `(-1) ^ n`.
* `B(1/t)` and `B(-1/t)` are obtained by evaluating each polynomial entry at the Laurent series
  `t⁻¹` (`HahnSeries.single (-1) 1`) and `-t⁻¹` (`HahnSeries.single (-1) (-1)`) respectively.
* `C(t)` is viewed inside the Laurent series through the canonical inclusion
  `HahnSeries.ofPowerSeries ℤ ℂ`, and `C(-t)` is `PowerSeries.rescale (-1)` applied entrywise.
* The first asked identity lives in matrices over `ℂ[[t]]`, the second one in matrices over
  `ℂ((t))`.
-/

namespace OMA.S_mo_208366

/-- The substitution `t ↦ -t` on Laurent series: the coefficient of `t ^ n` is multiplied by
`(-1) ^ n`. -/
noncomputable def negSubst (f : LaurentSeries ℂ) : LaurentSeries ℂ where
  coeff n := (-1 : ℂ) ^ n * f.coeff n
  isPWO_support' := f.isPWO_support.mono (fun n hn h => hn (by
    show (-1 : ℂ) ^ n * f.coeff n = 0
    rw [show f.coeff n = 0 from h, mul_zero]))

/-- If `A(t) = B(1/t) (ᵗA(-t)⁻¹) C(t)` with `A`, `B`, `C` of determinant one over Laurent series,
polynomials and power series, then `(ᵗC(-t)⁻¹) C(t) = 1` and `B(1/t) (ᵗB(-1/t)⁻¹) = 1`. -/
theorem main : ∀ (r : ℕ) (A : Matrix (Fin r) (Fin r) (LaurentSeries ℂ))
    (B : Matrix (Fin r) (Fin r) (Polynomial ℂ)) (C : Matrix (Fin r) (Fin r) (PowerSeries ℂ)),
    A.det = 1 → B.det = 1 → C.det = 1 →
    A = B.map (fun p => Polynomial.aeval (HahnSeries.single (-1 : ℤ) (1 : ℂ)) p) *
          ((A.map negSubst).transpose)⁻¹ *
          C.map (fun q => HahnSeries.ofPowerSeries ℤ ℂ q) →
    (((C.map (fun q => PowerSeries.rescale (-1 : ℂ) q)).transpose)⁻¹ * C = 1 ∧
      B.map (fun p => Polynomial.aeval (HahnSeries.single (-1 : ℤ) (1 : ℂ)) p) *
        ((B.map (fun p => Polynomial.aeval (HahnSeries.single (-1 : ℤ) (-1 : ℂ)) p)).transpose)⁻¹
        = 1) := by
  sorry

end OMA.S_mo_208366
