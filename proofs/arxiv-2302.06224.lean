import OMAStatements.S_arxiv_2302_06224
import Mathlib

/-!
Proof of the stated result on integer complexity (stabilisation under multiplication by 3).

* Every expression satisfies `eval ^ 3 ≤ 3 ^ ones` (induction; the sum case is a short case
  analysis on the smaller summand being 1, 2 or at least 3), so `m ^ 3 ≤ 3 ^ cx m` and hence
  `cx (3 ^ a * n) ≥ 3 a`.
* Multiplying a minimal expression by `1 + 1 + 1` gives `cx (3 m) ≤ cx m + 3`.
* So `g a = cx (3 ^ a * n) - 3 a` is a non-increasing sequence of natural numbers. At an index
  `a0` where it is minimal it is constant from then on, which says that `3 ^ a0 * n` is stable.
-/

namespace OMA.P230206224
open OMA.S_arxiv_2302_06224

lemma eval_pos : ∀ e : Expr, 1 ≤ e.eval
  | .one => le_rfl
  | .add a b => by have := eval_pos a; simp only [Expr.eval]; omega
  | .mul a b => by
      have ha := eval_pos a; have hb := eval_pos b
      simp only [Expr.eval]; exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))

lemma ones_pos : ∀ e : Expr, 1 ≤ e.ones
  | .one => le_rfl
  | .add a b => by have := ones_pos a; simp only [Expr.ones]; omega
  | .mul a b => by have := ones_pos a; simp only [Expr.ones]; omega

lemma add_cube {a b k1 k2 : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hk1 : 1 ≤ k1) (hk2 : 1 ≤ k2)
    (h1 : a ^ 3 ≤ 3 ^ k1) (h2 : b ^ 3 ≤ 3 ^ k2) (hab : a ≤ b) :
    (a + b) ^ 3 ≤ 3 ^ (k1 + k2) := by
  rw [pow_add]
  rcases Nat.lt_or_ge a 3 with h | h
  · interval_cases a
    · -- a = 1
      have h3 : 3 ≤ 3 ^ k1 := by
        calc 3 = 3 ^ 1 := by norm_num
          _ ≤ 3 ^ k1 := Nat.pow_le_pow_right (by norm_num) hk1
      rcases Nat.lt_or_ge b 3 with hb3 | hb3
      · interval_cases b
        · have : 3 ≤ 3 ^ k2 := by
            calc 3 = 3 ^ 1 := by norm_num
              _ ≤ 3 ^ k2 := Nat.pow_le_pow_right (by norm_num) hk2
          nlinarith
        · have : 9 ≤ 3 ^ k2 := by
            by_contra hc
            have hk : k2 < 2 := by
              by_contra hk; exact hc (by
                calc 9 = 3 ^ 2 := by norm_num
                  _ ≤ 3 ^ k2 := Nat.pow_le_pow_right (by norm_num) (by omega))
            interval_cases k2 <;> norm_num at h2
          nlinarith
      · have : (1 + b) ^ 3 ≤ 3 * b ^ 3 := by
          obtain ⟨c, rfl⟩ : ∃ c, b = c + 3 := ⟨b - 3, by omega⟩
          ring_nf
          nlinarith [Nat.zero_le (c ^ 3), Nat.zero_le (c ^ 2), Nat.zero_le c]
        calc (1 + b) ^ 3 ≤ 3 * b ^ 3 := this
          _ ≤ 3 ^ k1 * 3 ^ k2 := Nat.mul_le_mul h3 h2
    · -- a = 2
      have h9 : 9 ≤ 3 ^ k1 := by
        by_contra hc
        have hk : k1 < 2 := by
          by_contra hk; exact hc (by
            calc 9 = 3 ^ 2 := by norm_num
              _ ≤ 3 ^ k1 := Nat.pow_le_pow_right (by norm_num) (by omega))
        interval_cases k1 <;> norm_num at h1
      have : (2 + b) ^ 3 ≤ 9 * b ^ 3 := by
        obtain ⟨c, rfl⟩ : ∃ c, b = c + 2 := ⟨b - 2, by omega⟩
        ring_nf
        nlinarith [Nat.zero_le (c ^ 3), Nat.zero_le (c ^ 2), Nat.zero_le c]
      calc (2 + b) ^ 3 ≤ 9 * b ^ 3 := this
        _ ≤ 3 ^ k1 * 3 ^ k2 := Nat.mul_le_mul h9 h2
  · have hb3 : 3 ≤ b := le_trans h hab
    have : a + b ≤ a * b := by nlinarith
    calc (a + b) ^ 3 ≤ (a * b) ^ 3 := Nat.pow_le_pow_left this 3
      _ = a ^ 3 * b ^ 3 := by ring
      _ ≤ 3 ^ k1 * 3 ^ k2 := Nat.mul_le_mul h1 h2

lemma cube_le : ∀ e : Expr, e.eval ^ 3 ≤ 3 ^ e.ones
  | .one => by simp [Expr.eval, Expr.ones]
  | .add a b => by
      simp only [Expr.eval, Expr.ones]
      have ha := cube_le a; have hb := cube_le b
      rcases le_total a.eval b.eval with h | h
      · exact add_cube (eval_pos a) (eval_pos b) (ones_pos a) (ones_pos b) ha hb h
      · rw [add_comm a.eval, add_comm a.ones]
        exact add_cube (eval_pos b) (eval_pos a) (ones_pos b) (ones_pos a) hb ha h
  | .mul a b => by
      simp only [Expr.eval, Expr.ones]
      rw [mul_pow, pow_add]
      exact Nat.mul_le_mul (cube_le a) (cube_le b)

lemma exists_expr : ∀ m : ℕ, 1 ≤ m → ∃ e : Expr, e.eval = m
  | 0, h => absurd h (by norm_num)
  | 1, _ => ⟨.one, rfl⟩
  | m + 2, _ => by
      obtain ⟨e, he⟩ := exists_expr (m + 1) (by omega)
      exact ⟨.add e .one, by simp [Expr.eval, he]⟩

lemma cx_spec {m : ℕ} (hm : 1 ≤ m) : ∃ e : Expr, e.eval = m ∧ e.ones = cx m := by
  obtain ⟨e, he⟩ := exists_expr m hm
  have hne : {k | ∃ e : Expr, e.eval = m ∧ e.ones = k}.Nonempty := ⟨e.ones, e, he, rfl⟩
  exact Nat.sInf_mem hne

lemma cx_le (e : Expr) : cx e.eval ≤ e.ones := Nat.sInf_le ⟨e, rfl, rfl⟩

lemma cx3 {m : ℕ} (hm : 1 ≤ m) : cx (3 * m) ≤ cx m + 3 := by
  obtain ⟨e, he, hc⟩ := cx_spec hm
  have := cx_le (.mul (.add .one (.add .one .one)) e)
  simp only [Expr.eval, Expr.ones, he, hc] at this
  rw [show (1 + (1 + 1)) * m = 3 * m by ring] at this
  omega

lemma cx_lower {m : ℕ} (hm : 1 ≤ m) : m ^ 3 ≤ 3 ^ cx m := by
  obtain ⟨e, he, hc⟩ := cx_spec hm
  calc m ^ 3 = e.eval ^ 3 := by rw [he]
    _ ≤ 3 ^ e.ones := cube_le e
    _ = 3 ^ cx m := by rw [hc]

lemma cx_ge (n a : ℕ) (hn : 1 ≤ n) : 3 * a ≤ cx (3 ^ a * n) := by
  have h1 : 1 ≤ 3 ^ a * n := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h := cx_lower h1
  have h2 : 3 ^ (3 * a) ≤ (3 ^ a * n) ^ 3 := by
    rw [mul_pow, ← pow_mul, mul_comm a 3]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp (h2.trans h)

theorem sol : ∀ n : ℕ, 1 ≤ n → ∃ a : ℕ, IsStable (3 ^ a * n) := by
  intro n hn
  let g : ℕ → ℕ := fun a => cx (3 ^ a * n) - 3 * a
  have hg : ∀ a, cx (3 ^ a * n) = g a + 3 * a := fun a => by
    have := cx_ge n a hn; simp only [g]; omega
  have hmono : ∀ a, g (a + 1) ≤ g a := by
    intro a
    have h1 : 1 ≤ 3 ^ a * n := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have := cx3 h1
    rw [show 3 * (3 ^ a * n) = 3 ^ (a + 1) * n by ring, hg, hg] at this
    omega
  have hanti : ∀ a k, g (a + k) ≤ g a := by
    intro a k
    induction k with
    | zero => simp
    | succ k ih => exact (hmono (a + k)).trans ih
  have hne : (Set.range g).Nonempty := ⟨g 0, 0, rfl⟩
  obtain ⟨a0, ha0⟩ := Nat.sInf_mem hne
  refine ⟨a0, fun k => ?_⟩
  have hmin : g a0 ≤ g (a0 + k) := by rw [ha0]; exact Nat.sInf_le ⟨a0 + k, rfl⟩
  have heq : g (a0 + k) = g a0 := le_antisymm (hanti a0 k) hmin
  rw [show 3 ^ k * (3 ^ a0 * n) = 3 ^ (a0 + k) * n by ring, hg, hg, heq]
  ring

end OMA.P230206224

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_06224.main := OMA.P230206224.sol
