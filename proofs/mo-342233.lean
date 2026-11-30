import OMAStatements.S_mo_342233
import Mathlib

namespace OMA342233

inductive G4 | z | o | a | b
  deriving DecidableEq

open G4

instance : Fintype G4 := ⟨{z, o, a, b}, by intro x; cases x <;> simp⟩

def G4.add : G4 → G4 → G4
  | z, x => x
  | x, z => x
  | o, o => z
  | o, a => b
  | o, b => a
  | a, o => b
  | a, a => z
  | a, b => o
  | b, o => a
  | b, a => o
  | b, b => z

def G4.mul : G4 → G4 → G4
  | z, _ => z
  | _, z => z
  | o, x => x
  | x, o => x
  | a, a => b
  | a, b => o
  | b, a => o
  | b, b => a

def G4.inv : G4 → G4
  | z => z
  | o => o
  | a => b
  | b => a

instance : Add G4 := ⟨G4.add⟩
instance : Mul G4 := ⟨G4.mul⟩
instance : Zero G4 := ⟨z⟩
instance : One G4 := ⟨o⟩
instance : Neg G4 := ⟨id⟩
instance : Inv G4 := ⟨G4.inv⟩

instance : Field G4 where
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  add_comm := by decide
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  zero_mul := by decide
  mul_zero := by decide
  left_distrib := by decide
  right_distrib := by decide
  mul_comm := by decide
  exists_pair_ne := ⟨z, o, by decide⟩
  mul_inv_cancel := by decide
  inv_zero := rfl
  nnqsmul := _
  qsmul := _

theorem natCast_eq (n : ℕ) : (n : G4) = if n % 2 = 0 then z else o := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Nat.cast_succ, ih]
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · rw [if_pos h, if_neg (by omega)]; rfl
    · rw [if_neg (by omega), if_pos (by omega)]; rfl

instance : CharP G4 2 := by
  constructor
  intro x
  rw [natCast_eq]
  constructor
  · intro h
    split_ifs at h with hx
    all_goals first
      | exact Nat.dvd_of_mod_eq_zero hx
      | exact absurd h (fun h' => G4.noConfusion h')
  · intro h
    rw [if_pos (Nat.mod_eq_zero_of_dvd h)]
    rfl

instance alg : Algebra (ZMod 2) G4 := ZMod.algebra G4 2

def ev : G4 → (Fin 8 → ZMod 2)
  | z => ![0, 0, 0, 0, 0, 0, 0, 0]
  | o => ![1, 1, 1, 1, 0, 0, 0, 0]
  | a => ![1, 1, 0, 0, 1, 1, 1, 1]
  | b => ![0, 0, 1, 1, 1, 1, 1, 1]

theorem ev_add : ∀ x y : G4, ev (x + y) = ev x + ev y := by decide

def e : G4 →ₗ[ZMod 2] (Fin 8 → ZMod 2) where
  toFun := ev
  map_add' := ev_add
  map_smul' := by
    intro c x
    have hc : c = 0 ∨ c = 1 := by revert c; decide
    rcases hc with rfl | rfl
    · show ev ((0 : ZMod 2) • x) = (0 : ZMod 2) • ev x
      rw [zero_smul, zero_smul]
      show ev z = 0
      decide
    · show ev ((1 : ZMod 2) • x) = (1 : ZMod 2) • ev x
      rw [one_smul, one_smul]

def w (x : G4) : ℤ := ((Finset.univ.filter (fun i : Fin 8 => e x i ≠ 0)).card : ℤ)

theorem w_o : w o = 4 := by decide
theorem w_a : w a = 6 := by decide
theorem w_b : w b = 6 := by decide

theorem e_inj : Function.Injective e := by
  intro x y h
  have h' : ev x = ev y := h
  revert x y
  decide

theorem e_orth : ∀ x y : G4, (∑ i : Fin 8, e x i * e y i) = 0 := by
  intro x y
  show (∑ i : Fin 8, ev x i * ev y i) = 0
  revert x y
  decide

theorem aut_ab (σ : G4 ≃+* G4) (x : G4) (hx : x = a ∨ x = b) : σ x = a ∨ σ x = b := by
  have h0 : σ x ≠ z := by
    intro h
    have : σ x = σ 0 := by rw [h, map_zero]; rfl
    have := σ.injective this
    rcases hx with rfl | rfl <;> exact absurd this (by decide)
  have h1 : σ x ≠ o := by
    intro h
    have : σ x = σ 1 := by rw [h, map_one]; rfl
    have := σ.injective this
    rcases hx with rfl | rfl <;> exact absurd this (by decide)
  revert h0 h1
  cases σ x <;> simp

theorem w_aut (σ : G4 ≃+* G4) (x : G4) : w (σ x) = w x := by
  cases x with
  | z => rw [show z = (0 : G4) from rfl, map_zero]
  | o => rw [show o = (1 : G4) from rfl, map_one]
  | a => rcases aut_ab σ a (Or.inl rfl) with h | h <;> rw [h] <;> decide
  | b => rcases aut_ab σ b (Or.inr rfl) with h | h <;> rw [h] <;> decide

theorem finrank_G4 : Module.finrank (ZMod 2) G4 = 2 := by
  have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := G4)
  have hc : Fintype.card G4 = 4 := rfl
  rw [hc, ZMod.card] at h
  have : (2 : ℕ) ^ 2 = 2 ^ Module.finrank (ZMod 2) G4 := by rw [← h]; norm_num
  exact (Nat.pow_right_injective (le_refl 2) this).symm

theorem main_neg : ¬ (∀ (n : ℕ), 0 < n →
      ∀ (F : Type) [Field F] [Fintype F] [Algebra (ZMod 2) F],
        Module.finrank (ZMod 2) F = n →
        ∀ w : F → ℤ,
          (∃ (m : ℕ) (e : F →ₗ[ZMod 2] (Fin m → ZMod 2)),
            Function.Injective e ∧
            (∀ x : F, w x = ((Finset.univ.filter (fun i : Fin m => e x i ≠ 0)).card : ℤ)) ∧
            (∀ x y : F, (∑ i : Fin m, e x i * e y i) = 0)) →
          (∀ (σ : F ≃+* F) (x : F), w (σ x) = w x) →
          ∃ b : Module.Basis (Fin n) (ZMod 2) F,
            (∃ a : F, Set.range (fun i : Fin n => b i) =
              Set.range (fun σ : F ≃+* F => σ a)) ∧
            ∀ (i : Fin n) (x : F), w (b i * x) = w x) := by
  intro h
  obtain ⟨bs, ⟨a', ha'⟩, hw⟩ := h 2 (by norm_num) G4 finrank_G4 w ⟨8, e, e_inj, fun x => rfl, e_orth⟩ w_aut
  have hne : ∀ i, bs i ≠ 0 := fun i => bs.ne_zero i
  have hinj : bs 0 ≠ bs 1 := fun h => absurd (bs.injective h) (by decide)
  have h01 : bs 0 ≠ 1 := by
    intro h1
    have hmem : (1 : G4) ∈ Set.range (fun σ : G4 ≃+* G4 => σ a') := by
      rw [← ha']; exact ⟨0, h1⟩
    obtain ⟨σ, hσ⟩ := hmem
    have ha1 : a' = 1 := σ.injective (by simp only at hσ; rw [hσ, map_one])
    have hmem2 : bs 1 ∈ Set.range (fun σ : G4 ≃+* G4 => σ a') := by
      rw [← ha']; exact ⟨1, rfl⟩
    obtain ⟨τ, hτ⟩ := hmem2
    simp only [ha1, map_one] at hτ
    exact hinj (h1.trans hτ)
  have key := hw 0 1
  rw [mul_one] at key
  have h0 : bs 0 ≠ z := hne 0
  revert key h0 h01
  cases bs 0 <;> decide

end OMA342233

theorem OMA.solution : type_of% @OMA.S_mo_342233.main := OMA342233.main_neg
