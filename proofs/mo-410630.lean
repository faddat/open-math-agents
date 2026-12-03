import OMAStatements.S_mo_410630
import Mathlib

namespace OMA.X410630

open OMA.S_mo_410630

/-- `g 0 = g 1 = half`, the rest zero. -/
noncomputable def gh (r : ℕ) : ℚ →+ ℚ :=
  if r < 2 then (AddMonoidHom.mulLeft (1 / 2 : ℚ)) else 0

/-- `g 1 = id`, the rest zero. -/
def g1 (r : ℕ) : ℚ →+ ℚ := if r = 1 then AddMonoidHom.id ℚ else 0

theorem gh_apply (r : ℕ) (A : ℚ) : gh r A = if r < 2 then A / 2 else 0 := by
  unfold gh; split_ifs <;> simp; ring

theorem g1_apply (r : ℕ) (A : ℚ) : g1 r A = if r = 1 then A else 0 := by
  unfold g1; split_ifs <;> simp

theorem A6_gh : A6 ℚ gh := by
  refine ⟨fun A => ⟨2, fun r hr => ?_⟩, fun A N hN => ?_, fun lam hlam A r => ?_⟩
  · rw [gh_apply, if_neg (by omega)]
  · by_cases hA : A = 0
    · subst hA; simp
    · have hN2 : 2 ≤ N := by
        by_contra h
        have := hN 1 (by omega)
        rw [gh_apply, if_pos (by omega)] at this
        exact hA (by linarith)
      have : ∀ r ∈ Finset.range N, gh r A = if r < 2 then A / 2 else 0 := fun r _ => gh_apply r A
      rw [Finset.sum_congr rfl this, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul]
      have hf : (Finset.filter (fun r => r < 2) (Finset.range N)) = Finset.range 2 := by
        ext r; simp; omega
      rw [hf]; simp; ring
  · rw [gh_apply, if_pos (by omega)] at hlam
    have : lam = 0 := by linarith
    subst this; simp

theorem A6_g1 : A6 ℚ g1 := by
  refine ⟨fun A => ⟨2, fun r hr => ?_⟩, fun A N hN => ?_, fun lam hlam A r => ?_⟩
  · rw [g1_apply, if_neg (by omega)]
  · by_cases hA : A = 0
    · subst hA; simp
    · have hN2 : 2 ≤ N := by
        by_contra h
        have := hN 1 (by omega)
        rw [g1_apply, if_pos rfl] at this
        exact hA this
      have : ∀ r ∈ Finset.range N, g1 r A = if r = 1 then A else 0 := fun r _ => g1_apply r A
      rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' (Finset.range N) 1, if_pos (by simp; omega)]
  · rw [g1_apply, if_neg (by omega)] at hlam
    subst hlam; simp

theorem unique_g1 : Unique ℚ g1 := by
  intro A N B hB hA r hr
  have hB' : ∀ r, B r = if r = 1 then B r else 0 := by
    intro r
    obtain ⟨c, hc⟩ := hB r
    rw [← hc, g1_apply]; split_ifs <;> rfl
  rw [g1_apply]
  have hsum : A = if 1 < N then B 1 else 0 := by
    rw [hA, Finset.sum_congr rfl (fun r _ => hB' r), Finset.sum_ite_eq' (Finset.range N) 1]
    simp
  by_cases h1 : r = 1
  · subst h1; rw [if_pos rfl, hsum, if_pos hr]
  · rw [if_neg h1, hB' r, if_neg h1]

end OMA.X410630

open OMA.S_mo_410630 OMA.X410630 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_410630.main) := by
  rintro (h | h | h)
  · have := h ℚ gh A6_gh 1 2 (fun r => if r = 0 then 1 else 0) (fun r => ?_) (by simp) 0 (by norm_num)
    · rw [gh_apply] at this; norm_num at this
    · by_cases hr : r < 2
      · refine ⟨2 * (if r = 0 then 1 else 0), ?_⟩
        rw [gh_apply, if_pos hr]; ring
      · refine ⟨0, ?_⟩
        rw [gh_apply, if_neg hr, if_neg (by omega)]
  · obtain ⟨c, hc⟩ := h ℚ g1 A6_g1 unique_g1
    rw [g1_apply, if_neg (by norm_num)] at hc
    norm_num at hc
  · have := h ℚ g1 A6_g1 unique_g1 1 one_ne_zero 1 ⟨1, by rw [g1_apply, if_pos rfl]⟩
      (fun A s => ⟨by simp, by simp⟩)
    norm_num at this
