import OMAStatements.S_mo_402900
import Mathlib
open OMA.S_mo_402900 in
theorem OMA.solution : type_of% @OMA.S_mo_402900.main := by
  intro m hm h
  have hp : ∀ s ∈ offsets, ∀ q : ℕ, q ≤ 7 → 2 ≤ q → ¬ (m + s) % q = 0 := by
    intro s hs q hq7 hq2 hdvd
    have hpr := h s hs
    have hs1 : 1 ≤ s := by
      simp only [offsets, Finset.mem_insert, Finset.mem_singleton] at hs; omega
    have := (Nat.Prime.eq_one_or_self_of_dvd hpr q (Nat.dvd_of_mod_eq_zero hdvd))
    omega
  have h1 := hp 1 (by decide)
  have h31 := hp 31 (by decide)
  have h33 := hp 33 (by decide)
  have h39 := hp 39 (by decide)
  have h63 := hp 63 (by decide)
  have h91 := hp 91 (by decide)
  have h159 := hp 159 (by decide)
  have h169 := hp 169 (by decide)
  have h219 := hp 219 (by decide)
  have h235 := hp 235 (by decide)
  have a1 := h1 2 (by norm_num) le_rfl
  have a2 := h1 3 (by norm_num) (by norm_num)
  have a3 := h33 3 (by norm_num) (by norm_num)
  have b1 := h1 5 (by norm_num) (by norm_num)
  have b2 := h33 5 (by norm_num) (by norm_num)
  have b3 := h39 5 (by norm_num) (by norm_num)
  have b4 := h235 5 (by norm_num) (by norm_num)
  have c1 := h1 7 le_rfl (by norm_num)
  have c2 := h31 7 le_rfl (by norm_num)
  have c3 := h33 7 le_rfl (by norm_num)
  have c4 := h39 7 le_rfl (by norm_num)
  have c5 := h63 7 le_rfl (by norm_num)
  have c6 := h219 7 le_rfl (by norm_num)
  omega
