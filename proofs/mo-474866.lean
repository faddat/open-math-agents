import OMAStatements.S_mo_474866
import Mathlib

namespace OMA.X474866
open OMA.S_mo_474866 Matrix

noncomputable def scl {n : ℕ} (c : ℝ) (a : Coeff n) : Coeff n := ⟨c • a.val, fun i j => by simp [a.2 i j]⟩
def zc {n : ℕ} : Coeff n := ⟨0, fun _ _ => rfl⟩

theorem lower_scl {n : ℕ} (c : ℝ) (a : Coeff n) : lower (scl c a) = c • lower a := by
  simp [lower, scl, fromBlocks_smul]

theorem upper_scl {n : ℕ} (c : ℝ) (a : Coeff n) : upper (scl c a) = c • upper a := by
  simp [upper, scl, fromBlocks_smul]

theorem lower_zc {n : ℕ} : lower (zc : Coeff n) = 0 := by simp [lower, zc]
theorem upper_zc {n : ℕ} : upper (zc : Coeff n) = 0 := by simp [upper, zc]

theorem word_append {n : ℕ} (h : ℝ) (L1 L2 : List (Pair n)) :
    word h (L1 ++ L2) = word h L1 * word h L2 := by
  simp [word, List.map_append, List.prod_append]

theorem word_rep {n : ℕ} (h : ℝ) (m : ℕ) (p : Pair n) :
    word h (List.replicate m p) =
      (NormedSpace.exp (h • lower p.1) * NormedSpace.exp (h • upper p.2)) ^ m := by
  simp [word, List.map_replicate, List.prod_replicate]

noncomputable def expand {n : ℕ} (m : ℕ) (p : Pair n) : List (Pair n) :=
  List.replicate m (scl (m : ℝ)⁻¹ p.1, zc) ++ List.replicate m (zc, scl (m : ℝ)⁻¹ p.2)

theorem key {n : ℕ} (h : ℝ) (m : ℕ) (hm : 0 < m) (X : Big n) :
    NormedSpace.exp (h • ((m : ℝ)⁻¹ • X)) ^ m = NormedSpace.exp (h • X) := by
  rw [← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
  congr 2
  have : (m : ℝ) ≠ 0 := by positivity
  field_simp

theorem word_expand {n : ℕ} (h : ℝ) (m : ℕ) (hm : 0 < m) (p : Pair n) :
    word h (expand m p) = NormedSpace.exp (h • lower p.1) * NormedSpace.exp (h • upper p.2) := by
  rw [expand, word_append, word_rep, word_rep]
  simp only [lower_zc, upper_zc, smul_zero, NormedSpace.exp_zero, mul_one, one_mul,
    lower_scl, upper_scl, key h m hm]

theorem word_flat {n : ℕ} (h : ℝ) (m : ℕ) (hm : 0 < m) (L : List (Pair n)) :
    word h (L.flatMap (expand m)) = word h L := by
  induction L with
  | nil => simp [word]
  | cons p L ih =>
    rw [List.flatMap_cons, word_append, ih, word_expand h m hm]
    simp [word]

end OMA.X474866

open OMA.S_mo_474866 Matrix in
open scoped Matrix.Norms.Operator in
theorem OMA.solution : type_of% @OMA.S_mo_474866.main := by
  intro n _ A B C h _ _ L hf ε hε
  set M := (L.map fun p => ‖lower p.1‖ + ‖upper p.2‖).sum with hM
  obtain ⟨N, hN⟩ := exists_nat_gt (M / ε)
  have hm : 0 < N + 1 := Nat.succ_pos N
  refine ⟨L.flatMap (OMA.X474866.expand (N + 1)), ?_, ?_⟩
  · rw [OMA.X474866.word_flat h _ hm]; exact hf
  · intro p hp
    rw [List.mem_flatMap] at hp
    obtain ⟨q, hq, hpq⟩ := hp
    have hqM : ‖lower q.1‖ + ‖upper q.2‖ ≤ M := by
      apply List.single_le_sum
      · intro x hx
        rw [List.mem_map] at hx
        obtain ⟨r, _, rfl⟩ := hx
        positivity
      · exact List.mem_map.2 ⟨q, hq, rfl⟩
    have hMe : M < (N + 1 : ℕ) * ε := by
      rw [div_lt_iff₀ hε] at hN; push_cast; nlinarith
    have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have bnd : ∀ X : Big n, ‖X‖ ≤ M → ‖((N + 1 : ℕ) : ℝ)⁻¹ • X‖ < ε := by
      intro X hX
      rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_lt_iff₀ hpos]
      linarith
    have h1 : 0 ≤ ‖lower q.1‖ := norm_nonneg _
    have h2 : 0 ≤ ‖upper q.2‖ := norm_nonneg _
    rw [OMA.X474866.expand, List.mem_append, List.mem_replicate, List.mem_replicate] at hpq
    rcases hpq with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · refine ⟨?_, ?_⟩
      · rw [OMA.X474866.lower_scl]; exact bnd _ (by linarith)
      · rw [OMA.X474866.upper_zc, norm_zero]; exact hε
    · refine ⟨?_, ?_⟩
      · rw [OMA.X474866.lower_zc, norm_zero]; exact hε
      · rw [OMA.X474866.upper_scl]; exact bnd _ (by linarith)
