import OMAReductions.R_Erdos101_erdos_101_R5_H2_R5_H2_R1_H2_R2
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R5.H2.R5.H2.R1.H2.R2.H1`

Averaging over all colourings of the finite union `U` of the triples: a fixed triple is rainbow
for exactly `6 · 3^(|U|-3)` of the `3^|U|` colourings, so the total number of rainbow triples,
summed over all colourings, is `(2/9) 3^|U| ∑ |F i| ≥ (2/9) 3^|U| |I| D`, and some colouring
reaches the average.
-/

namespace OMA.Erdos101R5H2R5H2R1H2R2H1

/-- A triple is rainbow for exactly `6 · 3^(n-3)` of the `3^n` colourings. -/
lemma countA {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) (hS : S.card = 3) :
    27 * (Finset.univ.filter (fun f : V → Fin 3 => (S.image f).card = 3)).card
      = 6 * 3 ^ Fintype.card V := by
  classical
  have h1 : (Finset.univ.filter (fun f : V → Fin 3 => (S.image f).card = 3)).card
      = Fintype.card {f : V → Fin 3 // Function.Injective (fun x : {v // v ∈ S} => f x)} := by
    rw [Fintype.card_subtype]
    congr 1
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have key := (Finset.card_image_iff (s := S) (f := f)).trans Set.injOn_iff_injective
    rw [hS] at key
    exact key
  let e := Equiv.piEquivPiSubtypeProd (fun v => v ∈ S) (fun _ => Fin 3)
  have h2 : Fintype.card {f : V → Fin 3 // Function.Injective (fun x : {v // v ∈ S} => f x)}
      = Fintype.card ({g : {v // v ∈ S} → Fin 3 // Function.Injective g} ×
          ({v // v ∉ S} → Fin 3)) := by
    apply Fintype.card_congr
    refine (Equiv.subtypeEquiv e (fun f => ?_)).trans Equiv.prodSubtypeFstEquivSubtypeProd
    rfl
  have h3 : Fintype.card {g : {v // v ∈ S} → Fin 3 // Function.Injective g} = 6 := by
    rw [Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _), Fintype.card_embedding_eq]
    simp [hS]
  have hle : 3 ≤ Fintype.card V := by
    rw [← hS]; exact Finset.card_le_univ S
  have h4 : Fintype.card ({v // v ∉ S} → Fin 3) = 3 ^ (Fintype.card V - 3) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_coe, hS]
  rw [h1, h2, Fintype.card_prod, h3, h4]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
  rw [hk, Nat.add_sub_cancel_left, pow_add]
  ring

end OMA.Erdos101R5H2R5H2R1H2R2H1

open OMA.Erdos101R5H2R5H2R1H2R2H1 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R5_H2_R1_H2_R2.H1 := by
  intro α ι I F D hD h3
  classical
  set U : Finset α := I.biUnion (fun i => (F i).biUnion id) with hU
  let ext : (U → Fin 3) → α → Fin 3 := fun f a => if h : a ∈ U then f ⟨a, h⟩ else 0
  let R : (U → Fin 3) → ℕ := fun f =>
    ∑ i ∈ I, ((F i).filter (fun T => (T.image (ext f)).card = 3)).card
  suffices hs : ∃ f, 2 * (I.card * D) ≤ 9 * R f by
    obtain ⟨f, hf⟩ := hs
    exact ⟨ext f, hf⟩
  set u := Fintype.card U with hu
  have hT : ∀ i ∈ I, ∀ T ∈ F i,
      ∑ f : U → Fin 3, (if (T.image (ext f)).card = 3 then 9 else 0) = 2 * 3 ^ u := by
    intro i hi T hT
    have hsub : T ⊆ U := fun x hx =>
      Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_biUnion.mpr ⟨T, hT, hx⟩⟩
    set S : Finset U := T.subtype (· ∈ U) with hSdef
    have hS : S.card = 3 := by
      rw [hSdef, Finset.card_subtype, Finset.filter_true_of_mem (fun x hx => hsub hx)]
      exact h3 i hi T hT
    have himg : ∀ f : U → Fin 3, T.image (ext f) = S.image f := by
      intro f
      ext y
      simp only [Finset.mem_image, hSdef, Finset.mem_subtype, ext]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨⟨a, hsub ha⟩, ha, by simp [hsub ha]⟩
      · rintro ⟨⟨a, haU⟩, ha, rfl⟩
        exact ⟨a, ha, by simp [haU]⟩
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    simp_rw [himg]
    have := countA S hS
    rw [← hu] at this
    omega
  have hi : ∀ i ∈ I, ∑ f : U → Fin 3, 9 * ((F i).filter (fun T => (T.image (ext f)).card = 3)).card
      = 2 * 3 ^ u * (F i).card := by
    intro i hi
    calc ∑ f : U → Fin 3, 9 * ((F i).filter (fun T => (T.image (ext f)).card = 3)).card
        = ∑ f : U → Fin 3, ∑ T ∈ F i, (if (T.image (ext f)).card = 3 then 9 else 0) := by
          refine Finset.sum_congr rfl (fun f _ => ?_)
          rw [Finset.card_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun T _ => ?_)
          split_ifs <;> simp
      _ = ∑ T ∈ F i, ∑ f : U → Fin 3, (if (T.image (ext f)).card = 3 then 9 else 0) :=
          Finset.sum_comm
      _ = ∑ T ∈ F i, 2 * 3 ^ u := Finset.sum_congr rfl (fun T hT' => hT i hi T hT')
      _ = 2 * 3 ^ u * (F i).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have htot : ∑ f : U → Fin 3, 2 * (I.card * D) ≤ ∑ f : U → Fin 3, 9 * R f := by
    calc ∑ f : U → Fin 3, 2 * (I.card * D) = 3 ^ u * (2 * (I.card * D)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul]
      _ = ∑ i ∈ I, 2 * 3 ^ u * D := by
          rw [Finset.sum_const, smul_eq_mul]; ring
      _ ≤ ∑ i ∈ I, 2 * 3 ^ u * (F i).card :=
          Finset.sum_le_sum (fun i hi => Nat.mul_le_mul_left _ (hD i hi))
      _ = ∑ i ∈ I, ∑ f : U → Fin 3,
            9 * ((F i).filter (fun T => (T.image (ext f)).card = 3)).card :=
          Finset.sum_congr rfl (fun i hi' => (hi i hi').symm)
      _ = ∑ f : U → Fin 3, 9 * R f := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun f _ => ?_)
          simp only [R, Finset.mul_sum]
  obtain ⟨f, -, hf⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty htot
  exact ⟨f, hf⟩
