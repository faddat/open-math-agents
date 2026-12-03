import OMAStatements.S_mo_474898
import Mathlib

namespace OMA.X474898
open OMA.S_mo_474898

theorem ind {M : Type*} (A : PRAModel M) (p : Formula (Option M)) (Q : M → Prop)
    (hQ : ∀ a, p.holds A.toOperations (fun v => v.getD a) ↔ Q a) (h0 : Q A.zero)
    (hs : ∀ a, Q a → Q (A.succ a)) (a : M) : Q a := by
  rw [← hQ]
  exact A.induction_qf p ((hQ _).2 h0) (fun b hb => (hQ _).2 (hs b ((hQ b).1 hb))) a

theorem L0 {M : Type*} (A : PRAModel M) (a : M) : a = A.zero ∨ a = A.succ (A.pred a) :=
  ind A (.disj (.equal (.var none) .zero) (.equal (.var none) (.succ (.pred (.var none)))))
    (fun a => a = A.zero ∨ a = A.succ (A.pred a)) (fun _ => Iff.rfl) (Or.inl rfl)
    (fun b _ => Or.inr (by rw [A.pred_succ])) a

theorem L2 {M : Type*} (A : PRAModel M) (x y : M) :
    A.sub (A.succ x) (A.succ y) = A.sub x y :=
  ind A (.equal (.sub (.succ (.var (some x))) (.succ (.var none))) (.sub (.var (some x)) (.var none)))
    (fun y => A.sub (A.succ x) (A.succ y) = A.sub x y) (fun _ => Iff.rfl)
    (by rw [A.sub_succ, A.sub_zero, A.pred_succ, A.sub_zero])
    (fun b hb => by rw [A.sub_succ, hb, A.sub_succ]) y

theorem L6 {M : Type*} (A : PRAModel M) (y c : M) :
    A.add (A.succ y) c = A.succ (A.add y c) :=
  ind A (.equal (.add (.succ (.var (some y))) (.var none)) (.succ (.add (.var (some y)) (.var none))))
    (fun c => A.add (A.succ y) c = A.succ (A.add y c)) (fun _ => Iff.rfl)
    (by rw [A.add_zero, A.add_zero])
    (fun b hb => by rw [A.add_succ, hb, A.add_succ]) c

theorem L8 {M : Type*} (A : PRAModel M) (c : M) : A.add A.zero c = c :=
  ind A (.equal (.add .zero (.var none)) (.var none))
    (fun c => A.add A.zero c = c) (fun _ => Iff.rfl)
    (by rw [A.add_zero])
    (fun b hb => by rw [A.add_succ, hb]) c

theorem L5 {M : Type*} (A : PRAModel M) (x y : M) :
    A.sub x y = A.zero ∨ A.add y (A.sub x y) = x :=
  ind A (.disj (.equal (.sub (.var (some x)) (.var none)) .zero)
      (.equal (.add (.var none) (.sub (.var (some x)) (.var none))) (.var (some x))))
    (fun y => A.sub x y = A.zero ∨ A.add y (A.sub x y) = x) (fun _ => Iff.rfl)
    (Or.inr (by rw [A.sub_zero, L8]))
    (fun b hb => by
      rw [A.sub_succ]
      rcases L0 A (A.sub x b) with h | h
      · left; rw [h, A.pred_zero]
      · right
        rcases hb with hb | hb
        · exact absurd (h.symm.trans hb) (A.succ_ne_zero _)
        · rw [L6, ← A.add_succ, ← h, hb]) y

theorem P2 {M : Type*} (A : PRAModel M) (x y : M) :
    A.sub (A.succ x) y = A.succ A.zero → x = y := by
  intro h
  rcases L5 A (A.succ x) y with h1 | h1
  · exact absurd (h.symm.trans h1) (A.succ_ne_zero _)
  · rw [h, A.add_succ, A.add_zero] at h1
    exact (A.succ_inj h1).symm

theorem L7 {M : Type*} (A : PRAModel M) (x y : M) :
    A.sub (A.succ x) y = A.zero ∨ A.sub (A.succ x) y = A.succ (A.sub x y) := by
  rcases L0 A y with h | h
  · right; rw [h, A.sub_zero, A.sub_zero]
  · rw [h, L2, A.sub_succ]
    rcases L0 A (A.sub x (A.pred y)) with h2 | h2
    · left; exact h2
    · right; exact h2

theorem sign0 {M : Type*} (A : PRAModel M) (a : M) : A.sign a = A.zero → a = A.zero := by
  intro h
  rcases L0 A a with h1 | h1
  · exact h1
  · rw [h1, A.sign_succ] at h; exact absurd h (A.succ_ne_zero _)

end OMA.X474898

open OMA.S_mo_474898 in
theorem OMA.solution : type_of% @OMA.S_mo_474898.main := by
  intro M A
  refine ⟨fun x y h => ?_, OMA.X474898.P2 A, fun a h => ?_⟩
  · unfold PRAModel.lessTerm at h ⊢
    have h1 := OMA.X474898.sign0 A _ h
    rw [OMA.X474898.L2] at h1
    rcases OMA.X474898.L7 A x y with h2 | h2
    · left; rw [h2, A.sign_zero]
    · right; rw [h1] at h2; exact OMA.X474898.P2 A x y h2
  · rcases OMA.X474898.L0 A a with h1 | h1
    · rw [h1, A.pred_zero] at h; exact absurd h.symm (A.succ_ne_zero _)
    · rw [h1, h]
