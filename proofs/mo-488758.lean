import OMAStatements.S_mo_488758
import Mathlib

/-! Pumping argument: a long enough term in the set has a nested pair of subterms with the same
value, so the set contains terms whose leaf counts form an arithmetic progression with
difference c ≥ 1; leaf counts modulo 2c then separate it into two infinite parts. -/

namespace OMA.mo488758

open OMA.S_mo_488758

abbrev T := FreeMagma Unit

def len : T → ℕ
  | .of _ => 1
  | .mul a b => len a + len b

def depth : T → ℕ
  | .of _ => 0
  | .mul a b => max (depth a) (depth b) + 1

lemma len_pos (t : T) : 1 ≤ len t := by
  induction t with
  | of _ => simp [len]
  | mul a b ha _ => simp only [len]; omega

inductive Ctx
  | hole : Ctx
  | L : Ctx → T → Ctx
  | R : T → Ctx → Ctx

def plug : Ctx → T → T
  | .hole, w => w
  | .L c r, w => FreeMagma.mul (plug c w) r
  | .R l c, w => FreeMagma.mul l (plug c w)

def clen : Ctx → ℕ
  | .hole => 0
  | .L c r => clen c + len r
  | .R l c => len l + clen c

def comp : Ctx → Ctx → Ctx
  | .hole, d => d
  | .L c r, d => .L (comp c d) r
  | .R l c, d => .R l (comp c d)

lemma plug_comp (c d : Ctx) (w : T) : plug (comp c d) w = plug c (plug d w) := by
  induction c with
  | hole => rfl
  | L c r ih => simp only [comp, plug, ih]
  | R l c ih => simp only [comp, plug, ih]

lemma clen_comp (c d : Ctx) : clen (comp c d) = clen c + clen d := by
  induction c with
  | hole => simp [comp, clen]
  | L c r ih => simp only [comp, clen, ih]; omega
  | R l c ih => simp only [comp, clen, ih]; omega

lemma len_plug (c : Ctx) (w : T) : len (plug c w) = clen c + len w := by
  induction c with
  | hole => simp [plug, clen]
  | L c r ih => simp only [plug, len, clen, ih]; omega
  | R l c ih => simp only [plug, len, clen, ih]; omega

lemma eval_mul {M : Type} [Mul M] (x : M) (a b : T) :
    eval x (FreeMagma.mul a b) = eval x a * eval x b := rfl

lemma eval_plug {M : Type} [Mul M] (x : M) (c : Ctx) (w₁ w₂ : T)
    (h : eval x w₁ = eval x w₂) : eval x (plug c w₁) = eval x (plug c w₂) := by
  induction c with
  | hole => exact h
  | L c r ih => simp only [plug, eval_mul, ih]
  | R l c ih => simp only [plug, eval_mul, ih]

def down : T → T
  | .of u => .of u
  | .mul a b => if depth b ≤ depth a then a else b

def dctx : T → Ctx
  | .of _ => .hole
  | .mul a b => if depth b ≤ depth a then .L .hole b else .R a .hole

lemma plug_dctx (t : T) : plug (dctx t) (down t) = t := by
  cases t with
  | of u => rfl
  | mul a b =>
    simp only [dctx, down]
    split_ifs <;> rfl

lemma clen_dctx (t : T) (h : 0 < depth t) : 1 ≤ clen (dctx t) := by
  cases t with
  | of u => simp [depth] at h
  | mul a b =>
    simp only [dctx]
    split_ifs
    · simp only [clen]; have := len_pos b; omega
    · simp only [clen]; have := len_pos a; omega

lemma depth_down (t : T) (h : 0 < depth t) : depth (down t) + 1 = depth t := by
  cases t with
  | of u => simp [depth] at h
  | mul a b =>
    simp only [down, depth]
    split_ifs with hab <;> omega

def sub (t : T) (k : ℕ) : T := down^[k] t

lemma sub_succ (t : T) (k : ℕ) : sub t (k + 1) = down (sub t k) := by
  simp only [sub, Function.iterate_succ_apply']

lemma depth_sub (t : T) (k : ℕ) (hk : k ≤ depth t) : depth (sub t k) + k = depth t := by
  induction k with
  | zero => simp [sub]
  | succ k ih =>
    have h1 := ih (by omega)
    rw [sub_succ]
    have := depth_down (sub t k) (by omega)
    omega

lemma chain (t : T) (d : ℕ) : ∀ i, i + d ≤ depth t →
    ∃ C : Ctx, plug C (sub t (i + d)) = sub t i ∧ d ≤ clen C := by
  induction d with
  | zero => intro i _; exact ⟨.hole, rfl, by simp⟩
  | succ d ih =>
    intro i hi
    obtain ⟨C, hC, hlen⟩ := ih i (by omega)
    refine ⟨comp C (dctx (sub t (i + d))), ?_, ?_⟩
    · rw [plug_comp, show i + (d + 1) = i + d + 1 by omega, sub_succ, plug_dctx, hC]
    · rw [clen_comp]
      have hd := depth_sub t (i + d) (by omega)
      have := clen_dctx (sub t (i + d)) (by omega)
      omega

lemma finite_depth_le (n : ℕ) : {t : T | depth t ≤ n}.Finite := by
  induction n with
  | zero =>
    refine (Set.finite_singleton (FreeMagma.of ())).subset ?_
    intro t ht
    cases t with
    | of u => simp
    | mul a b => simp [depth] at ht
  | succ n ih =>
    refine ((Set.finite_singleton (FreeMagma.of ())).union
      ((ih.prod ih).image (fun p : T × T => FreeMagma.mul p.1 p.2))).subset ?_
    intro t ht
    cases t with
    | of u => simp
    | mul a b =>
      simp only [Set.mem_ofPred_eq, depth] at ht
      right
      exact ⟨(a, b), ⟨by simp only [Set.mem_ofPred_eq]; omega,
        by simp only [Set.mem_ofPred_eq]; omega⟩, rfl⟩

lemma iter_eval {M : Type} [Mul M] (x : M) (C : Ctx) (v : T)
    (h : eval x (plug C v) = eval x v) (k : ℕ) : eval x ((plug C)^[k] v) = eval x v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rw [eval_plug x C _ v ih, h]

lemma iter_len (C : Ctx) (v : T) (k : ℕ) : len ((plug C)^[k] v) = k * clen C + len v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', len_plug, ih]
    ring

lemma eval_len (q : ℕ) (t : T) :
    eval (M := Multiplicative (ZMod q)) (Multiplicative.ofAdd 1) t =
      Multiplicative.ofAdd ((len t : ℕ) : ZMod q) := by
  induction t with
  | of u => simp [eval, len]
  | mul a b ha hb =>
    rw [eval_mul, ha, hb]
    simp only [len, Nat.cast_add]
    rfl

end OMA.mo488758

open OMA.mo488758 OMA.S_mo_488758 in
theorem OMA.solution : type_of% @OMA.S_mo_488758.main := by
  intro M _ _ x m hinf
  classical
  have : Fintype M := Fintype.ofFinite M
  -- a term of large depth
  obtain ⟨t, ht, hdeep⟩ : ∃ t ∈ {t : FreeMagma Unit | eval x t = m},
      Fintype.card M + 1 ≤ depth t := by
    by_contra hcon
    push Not at hcon
    exact hinf ((finite_depth_le (Fintype.card M)).subset (fun t ht' => by
      have := hcon t ht'
      simp only [Set.mem_ofPred_eq]; omega))
  -- pigeonhole along the deepest path
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (Fintype.card M + 1) => eval x (sub t k)) (by simp)
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  obtain ⟨D, hD, -⟩ := chain t (i : ℕ) 0 (by omega)
  obtain ⟨C, hC, hClen⟩ := chain t ((j : ℕ) - i) (i : ℕ) (by omega)
  rw [show (i : ℕ) + ((j : ℕ) - i) = j by omega] at hC
  rw [Nat.zero_add] at hD
  change plug D (sub t i) = t at hD
  set v := sub t j with hv
  have hc1 : 1 ≤ clen C := le_trans (by omega) hClen
  have hCv : eval x (plug C v) = eval x v := by rw [hC]; exact heq
  -- the pumped family
  set fam : ℕ → FreeMagma Unit := fun k => plug D ((plug C)^[k] v) with hfam
  have hfam_eval : ∀ k, eval x (fam k) = m := by
    intro k
    have h1 : eval x ((plug C)^[k] v) = eval x (sub t i) := by
      rw [iter_eval x C v hCv k, ← hCv, hC]
    have h2 := eval_plug x D _ _ h1
    simp only [hfam]
    rw [h2, hD]
    exact ht
  have hfam_len : ∀ k, len (fam k) = clen D + len v + k * clen C := by
    intro k
    simp only [hfam]
    rw [len_plug, iter_len]
    ring
  set c := clen C with hcdef
  have : NeZero (2 * c) := ⟨by omega⟩
  have hfin : Finite (Multiplicative (ZMod (2 * c))) :=
    Finite.of_equiv (ZMod (2 * c)) Multiplicative.ofAdd
  set a : ℕ := clen D + len v
  refine ⟨Multiplicative (ZMod (2 * c)), hfin, inferInstance, Multiplicative.ofAdd 1,
    Multiplicative.ofAdd (a : ZMod (2 * c)), Multiplicative.ofAdd ((a + c : ℕ) : ZMod (2 * c)),
    ?_, ?_, ?_⟩
  · intro h
    have h' : ((a : ℕ) : ZMod (2 * c)) = ((a + c : ℕ) : ZMod (2 * c)) :=
      Multiplicative.ofAdd.injective h
    push_cast at h'
    have h0 : ((c : ℕ) : ZMod (2 * c)) = 0 := by linear_combination h'.symm
    rw [CharP.cast_eq_zero_iff (ZMod (2 * c)) (2 * c)] at h0
    have := Nat.le_of_dvd (by omega) h0
    omega
  · have hinj : Function.Injective (fun k : ℕ => fam (2 * k)) := by
      intro k l hkl
      have := congrArg len hkl
      simp only [hfam_len] at this
      have : 2 * k * c = 2 * l * c := by omega
      have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < c) this
      omega
    refine Set.infinite_of_injective_forall_mem hinj (fun k => ⟨hfam_eval _, ?_⟩)
    rw [eval_len, hfam_len]
    congr 1
    rw [ZMod.natCast_eq_natCast_iff']
    rw [show a + 2 * k * c = a + (2 * c) * k by ring, Nat.add_mul_mod_self_left]
  · have hinj : Function.Injective (fun k : ℕ => fam (2 * k + 1)) := by
      intro k l hkl
      have := congrArg len hkl
      simp only [hfam_len] at this
      have : (2 * k + 1) * c = (2 * l + 1) * c := by omega
      have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < c) this
      omega
    refine Set.infinite_of_injective_forall_mem hinj (fun k => ⟨hfam_eval _, ?_⟩)
    rw [eval_len, hfam_len]
    congr 1
    rw [ZMod.natCast_eq_natCast_iff']
    rw [show a + (2 * k + 1) * c = (a + c) + (2 * c) * k by ring, Nat.add_mul_mod_self_left]
