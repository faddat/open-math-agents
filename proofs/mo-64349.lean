import OMAStatements.S_mo_64349
import Mathlib

theorem OMA.m64_sum_nonpos (L : List ℝ) (h : ∀ x ∈ L, x ≤ 0) : L.sum ≤ 0 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.sum_cons]
    have := h a List.mem_cons_self
    have := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    linarith

open OMA.S_mo_64349 in
theorem OMA.m64_mass_cons {X : Type} [DecidableEq X] (p : X × ℝ) (P : List (X × ℝ)) (x : X) :
    mass (p :: P) x = (if p.1 = x then p.2 else 0) + mass P x := by
  simp [mass]

open OMA.S_mo_64349 in
theorem OMA.m64_mass_nil {X : Type} [DecidableEq X] (x : X) : mass ([] : List (X × ℝ)) x = 0 := by
  simp [mass]

open OMA.S_mo_64349 in
theorem OMA.m64_mass_append {X : Type} [DecidableEq X] (A B : List (X × ℝ)) (x : X) :
    mass (A ++ B) x = mass A x + mass B x := by
  simp [mass]

open OMA.S_mo_64349 in
theorem OMA.m64_total_cons {X : Type} (p : X × ℝ) (P : List (X × ℝ)) :
    total (p :: P) = p.2 + total P := by
  simp [total]

open OMA.S_mo_64349 in
theorem OMA.m64_total_append {X : Type} (A B : List (X × ℝ)) :
    total (A ++ B) = total A + total B := by
  simp [total]

open OMA.S_mo_64349 in
theorem OMA.m64_block_mass {X : Type} [DecidableEq X] (Q : List (X × ℝ)) (y x : X) (c : ℝ) :
    mass ((Q.filter fun q => decide (q.1 = y)).map fun q => (y, c * q.2)) x =
      if y = x then c * mass Q x else 0 := by
  induction Q with
  | nil => simp [mass]
  | cons q Q ih =>
    rw [List.filter_cons, OMA.m64_mass_cons]
    by_cases hq : q.1 = y
    · simp only [hq, decide_true, if_true, List.map_cons, OMA.m64_mass_cons, ih]
      split_ifs <;> ring
    · simp only [hq, decide_false, Bool.false_eq_true, if_false, ih]
      split_ifs with h1 h2 <;> first | ring1 | (subst h1; exact absurd h2 hq) | simp

open OMA.S_mo_64349 in
theorem OMA.m64_block_total {X : Type} [DecidableEq X] (Q : List (X × ℝ)) (y : X) (c : ℝ) :
    total ((Q.filter fun q => decide (q.1 = y)).map fun q => (y, c * q.2)) = c * mass Q y := by
  induction Q with
  | nil => simp [total, mass]
  | cons q Q ih =>
    rw [List.filter_cons, OMA.m64_mass_cons]
    by_cases hq : q.1 = y
    · simp only [hq, decide_true, if_true, List.map_cons, OMA.m64_total_cons, ih]
      ring
    · simp only [hq, decide_false, Bool.false_eq_true, if_false, ih]
      ring

open OMA.S_mo_64349 in
theorem OMA.m64_match_cons {X : Type} [DecidableEq X] (p : X × ℝ) (P Q : List (X × ℝ)) :
    matchParticles (p :: P) Q =
      ((Q.filter fun q => decide (q.1 = p.1)).map fun q => (p.1, p.2 * q.2)) ++ matchParticles P Q := by
  simp [matchParticles]

open OMA.S_mo_64349 in
theorem OMA.m64_mass_match {X : Type} [DecidableEq X] (P Q : List (X × ℝ)) (x : X) :
    mass (matchParticles P Q) x = mass P x * mass Q x := by
  induction P with
  | nil => simp [matchParticles, mass]
  | cons p P ih =>
    rw [OMA.m64_match_cons, OMA.m64_mass_append, OMA.m64_block_mass, ih, OMA.m64_mass_cons]
    split_ifs <;> ring

open OMA.S_mo_64349 in
theorem OMA.m64_total_match {X : Type} [DecidableEq X] (P Q : List (X × ℝ)) :
    total (matchParticles P Q) = (P.map fun p => p.2 * mass Q p.1).sum := by
  induction P with
  | nil => simp [matchParticles, total]
  | cons p P ih =>
    rw [OMA.m64_match_cons, OMA.m64_total_append, OMA.m64_block_total, ih, List.map_cons, List.sum_cons]

open OMA.S_mo_64349 in
theorem OMA.m64_mass_nonneg {X : Type} [DecidableEq X] (Q : List (X × ℝ)) (hQ : ∀ q ∈ Q, 0 ≤ q.2)
    (x : X) : 0 ≤ mass Q x := by
  unfold mass
  apply List.sum_nonneg
  intro a ha
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
  split_ifs
  · exact hQ q hq
  · exact le_refl 0

open OMA.S_mo_64349 in
theorem OMA.m64_le_mass {X : Type} [DecidableEq X] (P : List (X × ℝ)) (hP : ∀ q ∈ P, 0 ≤ q.2)
    (p : X × ℝ) (hp : p ∈ P) : p.2 ≤ mass P p.1 := by
  induction P with
  | nil => simp at hp
  | cons a P ih =>
    rw [OMA.m64_mass_cons]
    have hPa : ∀ q ∈ P, 0 ≤ q.2 := fun q hq => hP q (List.mem_cons_of_mem a hq)
    rcases List.mem_cons.mp hp with rfl | hp'
    · simp only [if_true]
      linarith [OMA.m64_mass_nonneg P hPa p.1]
    · have := ih hPa hp'
      split_ifs
      · linarith [hP a (List.mem_cons_self)]
      · linarith

open OMA.S_mo_64349 in
theorem OMA.m64_pos_mass {X : Type} [DecidableEq X] (P : List (X × ℝ)) (x : X)
    (h : 0 < mass P x) : ∃ p ∈ P, p.1 = x ∧ 0 < p.2 := by
  by_contra hc
  push Not at hc
  have : mass P x ≤ 0 := by
    unfold mass
    apply OMA.m64_sum_nonpos _
    intro a ha
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
    split_ifs with h1
    · exact hc q hq h1
    · exact le_refl 0
  linarith

open OMA.S_mo_64349 in
theorem OMA.m64_total_div {X : Type} (L : List (X × ℝ)) (c : ℝ) :
    total (L.map fun p => (p.1, p.2 / c)) = total L / c := by
  induction L with
  | nil => simp [total]
  | cons a L ih => rw [List.map_cons, OMA.m64_total_cons, OMA.m64_total_cons, ih, add_div]

open OMA.S_mo_64349 in
theorem OMA.m64_mass_div {X : Type} [DecidableEq X] (L : List (X × ℝ)) (c : ℝ) (x : X) :
    mass (L.map fun p => (p.1, p.2 / c)) x = mass L x / c := by
  induction L with
  | nil => simp [mass]
  | cons a L ih =>
    rw [List.map_cons, OMA.m64_mass_cons, OMA.m64_mass_cons, ih]
    split_ifs <;> ring

open OMA.S_mo_64349 in
theorem OMA.solution : type_of% @OMA.S_mo_64349.main := by
  intro X _ P Q hP hQ
  refine ⟨fun x => OMA.m64_mass_match P Q x, ⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
  · rw [OMA.m64_total_match] at h
    by_contra hc
    push Not at hc
    have : (P.map fun p => p.2 * mass Q p.1).sum ≤ 0 := by
      apply OMA.m64_sum_nonpos _
      intro a ha
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
      have h1 := hP p hp
      have h2 := OMA.m64_mass_nonneg Q hQ p.1
      by_contra hpos
      push Not at hpos
      have hp2 : 0 < p.2 := by
        rcases h1.lt_or_eq with h1 | h1
        · exact h1
        · rw [← h1] at hpos; simp at hpos
      have hq2 : 0 < mass Q p.1 := by
        rcases h2.lt_or_eq with h2 | h2
        · exact h2
        · rw [← h2] at hpos; simp at hpos
      have := hc p.1 (lt_of_lt_of_le hp2 (OMA.m64_le_mass P hP p hp))
      linarith
    linarith
  · obtain ⟨x, hx1, hx2⟩ := h
    obtain ⟨p, hp, rfl, hp2⟩ := OMA.m64_pos_mass P x hx1
    rw [OMA.m64_total_match]
    have hle : p.2 * mass Q p.1 ≤ (P.map fun p => p.2 * mass Q p.1).sum := by
      apply List.single_le_sum
      · intro a ha
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
        exact mul_nonneg (hP r hr) (OMA.m64_mass_nonneg Q hQ r.1)
      · exact List.mem_map.mpr ⟨p, hp, rfl⟩
    have := mul_pos hp2 hx2
    linarith
  · refine ⟨?_, fun x => ?_⟩
    · unfold OMA.S_mo_64349.normalize
      rw [OMA.m64_total_div, div_self h.ne']
    · unfold OMA.S_mo_64349.normalize
      rw [OMA.m64_mass_div, OMA.m64_mass_match]
