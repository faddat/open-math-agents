import OMAReductions.R_mo_507809_R1_H1_R1
import Mathlib

namespace OMA.P_mo_507809_R1_H1_R1_H2

open OMA.S_mo_507809

lemma one_mem : (1 : ℕ) ∈ layer 0 := by simp [layer]

lemma stepA {n x y k : ℕ} (hx : x ∈ layer n) (h : 2 ^ k * y = 3 * x + 1) (hy : y % 2 = 1) :
    y ∈ layer (n + 1) := by
  have e : (3 * x + 1).divMaxPow 2 = y := by
    unfold Nat.divMaxPow
    rw [Nat.maxPowDvdDiv_of_pow_mul_eq (by omega) h (by omega)]
  simp only [layer, Finset.mem_union, Finset.mem_image]
  exact Or.inl ⟨x, hx, e⟩

lemma stepB {n x y k : ℕ} (hx : x ∈ layer n) (h : 2 ^ k * y = 3 * x + 3) (hy : y % 2 = 1) :
    y ∈ layer (n + 1) := by
  have e : (3 * x + 3).divMaxPow 2 = y := by
    unfold Nat.divMaxPow
    rw [Nat.maxPowDvdDiv_of_pow_mul_eq (by omega) h (by omega)]
  simp only [layer, Finset.mem_union, Finset.mem_image]
  exact Or.inr ⟨x, hx, e⟩

lemma mem_37 : (37 : ℕ) ∈ layer 21 := by
  have h1 := stepB (n := 0) (x := 1) (y := 3) (k := 1) one_mem (by norm_num) (by norm_num)
  have h2 := stepA (n := 1) (x := 3) (y := 5) (k := 1) h1 (by norm_num) (by norm_num)
  have h3 := stepB (n := 2) (x := 5) (y := 9) (k := 1) h2 (by norm_num) (by norm_num)
  have h4 := stepA (n := 3) (x := 9) (y := 7) (k := 2) h3 (by norm_num) (by norm_num)
  have h5 := stepA (n := 4) (x := 7) (y := 11) (k := 1) h4 (by norm_num) (by norm_num)
  have h6 := stepA (n := 5) (x := 11) (y := 17) (k := 1) h5 (by norm_num) (by norm_num)
  have h7 := stepA (n := 6) (x := 17) (y := 13) (k := 2) h6 (by norm_num) (by norm_num)
  have h8 := stepB (n := 7) (x := 13) (y := 21) (k := 1) h7 (by norm_num) (by norm_num)
  have h9 := stepB (n := 8) (x := 21) (y := 33) (k := 1) h8 (by norm_num) (by norm_num)
  have h10 := stepA (n := 9) (x := 33) (y := 25) (k := 2) h9 (by norm_num) (by norm_num)
  have h11 := stepB (n := 10) (x := 25) (y := 39) (k := 1) h10 (by norm_num) (by norm_num)
  have h12 := stepA (n := 11) (x := 39) (y := 59) (k := 1) h11 (by norm_num) (by norm_num)
  have h13 := stepA (n := 12) (x := 59) (y := 89) (k := 1) h12 (by norm_num) (by norm_num)
  have h14 := stepA (n := 13) (x := 89) (y := 67) (k := 2) h13 (by norm_num) (by norm_num)
  have h15 := stepA (n := 14) (x := 67) (y := 101) (k := 1) h14 (by norm_num) (by norm_num)
  have h16 := stepB (n := 15) (x := 101) (y := 153) (k := 1) h15 (by norm_num) (by norm_num)
  have h17 := stepA (n := 16) (x := 153) (y := 115) (k := 2) h16 (by norm_num) (by norm_num)
  have h18 := stepA (n := 17) (x := 115) (y := 173) (k := 1) h17 (by norm_num) (by norm_num)
  have h19 := stepA (n := 18) (x := 173) (y := 65) (k := 3) h18 (by norm_num) (by norm_num)
  have h20 := stepA (n := 19) (x := 65) (y := 49) (k := 2) h19 (by norm_num) (by norm_num)
  have h21 := stepA (n := 20) (x := 49) (y := 37) (k := 2) h20 (by norm_num) (by norm_num)
  exact h21

lemma mem_43 : (43 : ℕ) ∈ layer 18 := by
  have h1 := stepB (n := 0) (x := 1) (y := 3) (k := 1) one_mem (by norm_num) (by norm_num)
  have h2 := stepA (n := 1) (x := 3) (y := 5) (k := 1) h1 (by norm_num) (by norm_num)
  have h3 := stepB (n := 2) (x := 5) (y := 9) (k := 1) h2 (by norm_num) (by norm_num)
  have h4 := stepA (n := 3) (x := 9) (y := 7) (k := 2) h3 (by norm_num) (by norm_num)
  have h5 := stepA (n := 4) (x := 7) (y := 11) (k := 1) h4 (by norm_num) (by norm_num)
  have h6 := stepA (n := 5) (x := 11) (y := 17) (k := 1) h5 (by norm_num) (by norm_num)
  have h7 := stepA (n := 6) (x := 17) (y := 13) (k := 2) h6 (by norm_num) (by norm_num)
  have h8 := stepB (n := 7) (x := 13) (y := 21) (k := 1) h7 (by norm_num) (by norm_num)
  have h9 := stepB (n := 8) (x := 21) (y := 33) (k := 1) h8 (by norm_num) (by norm_num)
  have h10 := stepA (n := 9) (x := 33) (y := 25) (k := 2) h9 (by norm_num) (by norm_num)
  have h11 := stepB (n := 10) (x := 25) (y := 39) (k := 1) h10 (by norm_num) (by norm_num)
  have h12 := stepA (n := 11) (x := 39) (y := 59) (k := 1) h11 (by norm_num) (by norm_num)
  have h13 := stepA (n := 12) (x := 59) (y := 89) (k := 1) h12 (by norm_num) (by norm_num)
  have h14 := stepB (n := 13) (x := 89) (y := 135) (k := 1) h13 (by norm_num) (by norm_num)
  have h15 := stepA (n := 14) (x := 135) (y := 203) (k := 1) h14 (by norm_num) (by norm_num)
  have h16 := stepA (n := 15) (x := 203) (y := 305) (k := 1) h15 (by norm_num) (by norm_num)
  have h17 := stepA (n := 16) (x := 305) (y := 229) (k := 2) h16 (by norm_num) (by norm_num)
  have h18 := stepA (n := 17) (x := 229) (y := 43) (k := 4) h17 (by norm_num) (by norm_num)
  exact h18

lemma mem_49 : (49 : ℕ) ∈ layer 20 := by
  have h1 := stepB (n := 0) (x := 1) (y := 3) (k := 1) one_mem (by norm_num) (by norm_num)
  have h2 := stepA (n := 1) (x := 3) (y := 5) (k := 1) h1 (by norm_num) (by norm_num)
  have h3 := stepB (n := 2) (x := 5) (y := 9) (k := 1) h2 (by norm_num) (by norm_num)
  have h4 := stepA (n := 3) (x := 9) (y := 7) (k := 2) h3 (by norm_num) (by norm_num)
  have h5 := stepA (n := 4) (x := 7) (y := 11) (k := 1) h4 (by norm_num) (by norm_num)
  have h6 := stepA (n := 5) (x := 11) (y := 17) (k := 1) h5 (by norm_num) (by norm_num)
  have h7 := stepA (n := 6) (x := 17) (y := 13) (k := 2) h6 (by norm_num) (by norm_num)
  have h8 := stepB (n := 7) (x := 13) (y := 21) (k := 1) h7 (by norm_num) (by norm_num)
  have h9 := stepB (n := 8) (x := 21) (y := 33) (k := 1) h8 (by norm_num) (by norm_num)
  have h10 := stepA (n := 9) (x := 33) (y := 25) (k := 2) h9 (by norm_num) (by norm_num)
  have h11 := stepB (n := 10) (x := 25) (y := 39) (k := 1) h10 (by norm_num) (by norm_num)
  have h12 := stepA (n := 11) (x := 39) (y := 59) (k := 1) h11 (by norm_num) (by norm_num)
  have h13 := stepA (n := 12) (x := 59) (y := 89) (k := 1) h12 (by norm_num) (by norm_num)
  have h14 := stepA (n := 13) (x := 89) (y := 67) (k := 2) h13 (by norm_num) (by norm_num)
  have h15 := stepA (n := 14) (x := 67) (y := 101) (k := 1) h14 (by norm_num) (by norm_num)
  have h16 := stepB (n := 15) (x := 101) (y := 153) (k := 1) h15 (by norm_num) (by norm_num)
  have h17 := stepA (n := 16) (x := 153) (y := 115) (k := 2) h16 (by norm_num) (by norm_num)
  have h18 := stepA (n := 17) (x := 115) (y := 173) (k := 1) h17 (by norm_num) (by norm_num)
  have h19 := stepA (n := 18) (x := 173) (y := 65) (k := 3) h18 (by norm_num) (by norm_num)
  have h20 := stepA (n := 19) (x := 65) (y := 49) (k := 2) h19 (by norm_num) (by norm_num)
  exact h20

lemma mem_57 : (57 : ℕ) ∈ layer 17 := by
  have h1 := stepB (n := 0) (x := 1) (y := 3) (k := 1) one_mem (by norm_num) (by norm_num)
  have h2 := stepA (n := 1) (x := 3) (y := 5) (k := 1) h1 (by norm_num) (by norm_num)
  have h3 := stepB (n := 2) (x := 5) (y := 9) (k := 1) h2 (by norm_num) (by norm_num)
  have h4 := stepA (n := 3) (x := 9) (y := 7) (k := 2) h3 (by norm_num) (by norm_num)
  have h5 := stepA (n := 4) (x := 7) (y := 11) (k := 1) h4 (by norm_num) (by norm_num)
  have h6 := stepA (n := 5) (x := 11) (y := 17) (k := 1) h5 (by norm_num) (by norm_num)
  have h7 := stepA (n := 6) (x := 17) (y := 13) (k := 2) h6 (by norm_num) (by norm_num)
  have h8 := stepB (n := 7) (x := 13) (y := 21) (k := 1) h7 (by norm_num) (by norm_num)
  have h9 := stepB (n := 8) (x := 21) (y := 33) (k := 1) h8 (by norm_num) (by norm_num)
  have h10 := stepB (n := 9) (x := 33) (y := 51) (k := 1) h9 (by norm_num) (by norm_num)
  have h11 := stepA (n := 10) (x := 51) (y := 77) (k := 1) h10 (by norm_num) (by norm_num)
  have h12 := stepB (n := 11) (x := 77) (y := 117) (k := 1) h11 (by norm_num) (by norm_num)
  have h13 := stepB (n := 12) (x := 117) (y := 177) (k := 1) h12 (by norm_num) (by norm_num)
  have h14 := stepA (n := 13) (x := 177) (y := 133) (k := 2) h13 (by norm_num) (by norm_num)
  have h15 := stepB (n := 14) (x := 133) (y := 201) (k := 1) h14 (by norm_num) (by norm_num)
  have h16 := stepA (n := 15) (x := 201) (y := 151) (k := 2) h15 (by norm_num) (by norm_num)
  have h17 := stepB (n := 16) (x := 151) (y := 57) (k := 3) h16 (by norm_num) (by norm_num)
  exact h17

lemma mem_65 : (65 : ℕ) ∈ layer 19 := by
  have h1 := stepB (n := 0) (x := 1) (y := 3) (k := 1) one_mem (by norm_num) (by norm_num)
  have h2 := stepA (n := 1) (x := 3) (y := 5) (k := 1) h1 (by norm_num) (by norm_num)
  have h3 := stepB (n := 2) (x := 5) (y := 9) (k := 1) h2 (by norm_num) (by norm_num)
  have h4 := stepA (n := 3) (x := 9) (y := 7) (k := 2) h3 (by norm_num) (by norm_num)
  have h5 := stepA (n := 4) (x := 7) (y := 11) (k := 1) h4 (by norm_num) (by norm_num)
  have h6 := stepA (n := 5) (x := 11) (y := 17) (k := 1) h5 (by norm_num) (by norm_num)
  have h7 := stepA (n := 6) (x := 17) (y := 13) (k := 2) h6 (by norm_num) (by norm_num)
  have h8 := stepB (n := 7) (x := 13) (y := 21) (k := 1) h7 (by norm_num) (by norm_num)
  have h9 := stepB (n := 8) (x := 21) (y := 33) (k := 1) h8 (by norm_num) (by norm_num)
  have h10 := stepA (n := 9) (x := 33) (y := 25) (k := 2) h9 (by norm_num) (by norm_num)
  have h11 := stepB (n := 10) (x := 25) (y := 39) (k := 1) h10 (by norm_num) (by norm_num)
  have h12 := stepA (n := 11) (x := 39) (y := 59) (k := 1) h11 (by norm_num) (by norm_num)
  have h13 := stepA (n := 12) (x := 59) (y := 89) (k := 1) h12 (by norm_num) (by norm_num)
  have h14 := stepA (n := 13) (x := 89) (y := 67) (k := 2) h13 (by norm_num) (by norm_num)
  have h15 := stepA (n := 14) (x := 67) (y := 101) (k := 1) h14 (by norm_num) (by norm_num)
  have h16 := stepB (n := 15) (x := 101) (y := 153) (k := 1) h15 (by norm_num) (by norm_num)
  have h17 := stepA (n := 16) (x := 153) (y := 115) (k := 2) h16 (by norm_num) (by norm_num)
  have h18 := stepA (n := 17) (x := 115) (y := 173) (k := 1) h17 (by norm_num) (by norm_num)
  have h19 := stepA (n := 18) (x := 173) (y := 65) (k := 3) h18 (by norm_num) (by norm_num)
  exact h19

end OMA.P_mo_507809_R1_H1_R1_H2

theorem OMA.solution : OMA.R_mo_507809_R1_H1_R1.H2 :=
  ⟨⟨_, OMA.P_mo_507809_R1_H1_R1_H2.mem_37⟩, ⟨_, OMA.P_mo_507809_R1_H1_R1_H2.mem_43⟩,
    ⟨_, OMA.P_mo_507809_R1_H1_R1_H2.mem_49⟩, ⟨_, OMA.P_mo_507809_R1_H1_R1_H2.mem_57⟩,
    ⟨_, OMA.P_mo_507809_R1_H1_R1_H2.mem_65⟩⟩
