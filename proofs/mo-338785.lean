import OMAStatements.S_mo_338785
import Mathlib

open OMA.S_mo_338785 MeasureTheory

namespace OMA.P_mo_338785

lemma mb {s : Set ℝ} (hs : MeasurableSet s) : MeasurableSet[borel ℝ] s := by
  rw [← BorelSpace.measurable_eq]; exact hs

lemma memF {T Ω : Type} (X : T → Ω → ℝ) (S : Set T) {t : T} (ht : t ∈ S) {s : Set ℝ}
    (hs : MeasurableSet[borel ℝ] s) : MeasurableSet[F X S] (X t ⁻¹' s) :=
  le_iSup₂ (f := fun t (_ : t ∈ S) => MeasurableSpace.comap (X t) (borel ℝ)) t ht _ ⟨s, hs, rfl⟩

lemma F_mono {T Ω : Type} (X : T → Ω → ℝ) {S S' : Set T} (h : S ⊆ S') : F X S ≤ F X S' :=
  iSup₂_le fun t ht => le_iSup₂ (f := fun t (_ : t ∈ S') => MeasurableSpace.comap (X t) (borel ℝ))
    t (h ht)

lemma F_empty {T Ω : Type} (X : T → Ω → ℝ) {S : Set T} (h : S = ∅) : F X S ≤ ⊥ :=
  iSup₂_le fun t ht => by rw [h] at ht; exact absurd ht (Set.notMem_empty t)

lemma det {T Ω : Type} (X : T → Ω → ℝ) (S : Set T) (ω ω' : Ω) (h : ∀ t ∈ S, X t ω = X t ω')
    (A : Set Ω) (hA : MeasurableSet[F X S] A) : ω ∈ A ↔ ω' ∈ A := by
  let M : MeasurableSpace Ω :=
    { MeasurableSet' := fun A => (ω ∈ A ↔ ω' ∈ A)
      measurableSet_empty := by simp
      measurableSet_compl := fun s hs => by
        simp only [Set.mem_compl_iff]; exact not_congr hs
      measurableSet_iUnion := fun f hf => by
        simp only [Set.mem_iUnion]; exact exists_congr hf }
  have hle : F X S ≤ M := by
    refine iSup₂_le fun t ht => ?_
    rintro s ⟨B, _, rfl⟩
    show ω ∈ X t ⁻¹' B ↔ ω' ∈ X t ⁻¹' B
    simp only [Set.mem_preimage, h t ht]
  exact hle A hA

lemma part1 (T Ω : Type) (X : T → Ω → ℝ)
    (hsurj : Function.Surjective (fun (ω : Ω) (t : T) => X t ω)) (S S' : Set T) :
    F X S ⊓ F X S' = F X (S ∩ S') := by
  classical
  apply le_antisymm
  · intro A hA
    obtain ⟨hAS, hAS'⟩ := hA
    rcases isEmpty_or_nonempty Ω with hΩ | hne
    · have : A = ∅ := Set.eq_empty_of_isEmpty A
      rw [this]; exact @MeasurableSet.empty _ (F X (S ∩ S'))
    obtain ⟨ω0⟩ := hne
    let g : (T → ℝ) → Ω := Function.surjInv hsurj
    have hg : ∀ v : T → ℝ, ∀ t, X t (g v) = v t := fun v t =>
      congrFun (Function.surjInv_eq hsurj v) t
    let φ : Ω → Ω := fun ω => g (fun t => if t ∈ S ∩ S' then X t ω else X t ω0)
    have hφ : ∀ ω t, X t (φ ω) = if t ∈ S ∩ S' then X t ω else X t ω0 := fun ω t => hg _ t
    have hmeas : Measurable[F X (S ∩ S'), F X S] φ := by
      rw [measurable_iff_comap_le]
      show MeasurableSpace.comap φ (⨆ t ∈ S, MeasurableSpace.comap (X t) (borel ℝ)) ≤ _
      rw [MeasurableSpace.comap_iSup]
      refine iSup_le fun t => ?_
      rw [MeasurableSpace.comap_iSup]
      refine iSup_le fun ht => ?_
      rw [MeasurableSpace.comap_comp]
      by_cases htt : t ∈ S ∩ S'
      · have : X t ∘ φ = X t := funext fun ω => by simp [Function.comp, hφ, htt]
        rw [this]
        exact le_iSup₂ (f := fun t (_ : t ∈ S ∩ S') => MeasurableSpace.comap (X t) (borel ℝ)) t htt
      · have : X t ∘ φ = fun _ => X t ω0 := funext fun ω => by simp [Function.comp, hφ, htt]
        rw [this]
        exact (@measurable_const _ _ (borel ℝ) (F X (S ∩ S')) (X t ω0)).comap_le
    have hpre : φ ⁻¹' A = A := by
      ext ω
      simp only [Set.mem_preimage]
      let ψ : Ω → Ω := fun _ => g (fun t => if t ∈ S then X t ω else X t (φ ω))
      have h1 : ψ ω ∈ A ↔ ω ∈ A := by
        refine det X S (ψ ω) ω (fun t ht => ?_) A hAS
        simp [ψ, hg, ht]
      have h2 : ψ ω ∈ A ↔ φ ω ∈ A := by
        refine det X S' (ψ ω) (φ ω) (fun t ht => ?_) A hAS'
        by_cases htS : t ∈ S
        · simp only [ψ, hg, htS, if_true]
          rw [hφ]; simp [htS, ht]
        · simp [ψ, hg, htS]
      rw [← h2, h1]
    rw [← hpre]
    exact hmeas hAS
  · exact le_inf (F_mono X Set.inter_subset_left) (F_mono X Set.inter_subset_right)

lemma not_bot_of {Ω : Type} {m : MeasurableSpace Ω} {A : Set Ω} (hA : MeasurableSet[m] A)
    (a b : Ω) (ha : a ∈ A) (hb : b ∉ A) {m' : MeasurableSpace Ω} (hm' : m' ≤ ⊥) : m ≠ m' := by
  intro h
  rw [h] at hA
  have := hm' A hA
  rw [MeasurableSpace.measurableSet_bot_iff] at this
  rcases this with h0 | h0
  · rw [h0] at ha; exact ha
  · rw [h0] at hb; exact hb (Set.mem_univ b)

abbrev Xc : ℕ → (ℕ → ℝ) → ℝ := fun k x => x k

def tailSet : Set (ℕ → ℝ) := {x | ∃ N, ∀ k, N ≤ k → x k = 0}

lemma tail_meas : MeasurableSet[⨅ n : ℕ, F Xc (Set.Ici n)] tailSet := by
  rw [MeasurableSpace.measurableSet_iInf]
  intro n
  have e : tailSet = ⋃ N : ℕ, ⋂ k : ℕ, ⋂ (_ : n ≤ k ∧ N ≤ k), Xc k ⁻¹' {0} := by
    ext x
    simp only [tailSet, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨N, hN⟩; exact ⟨N, fun k hk => hN k hk.2⟩
    · rintro ⟨N, hN⟩; exact ⟨max N n, fun k hk => hN k ⟨le_of_max_le_right hk, le_of_max_le_left hk⟩⟩
  rw [e]
  refine MeasurableSet.iUnion fun N => MeasurableSet.iInter fun k => MeasurableSet.iInter fun hk => ?_
  exact memF Xc (Set.Ici n) (Set.mem_Ici.mpr hk.1) (mb (measurableSet_singleton 0))

lemma zero_mem : (0 : ℕ → ℝ) ∈ tailSet := ⟨0, fun _ _ => rfl⟩

lemma one_not_mem : (1 : ℕ → ℝ) ∉ tailSet := by
  rintro ⟨N, hN⟩
  have := hN N le_rfl
  simp at this

end OMA.P_mo_338785

open OMA.P_mo_338785 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_338785.main := by
  refine ⟨part1, ?_, ?_, ?_⟩
  · have hA : MeasurableSet[F (fun (_ : Bool) (x : ℝ) => x) {true} ⊓
        F (fun (_ : Bool) (x : ℝ) => x) {false}] (Set.Iio (0 : ℝ)) :=
      ⟨memF (fun (_ : Bool) (x : ℝ) => x) {true} (Set.mem_singleton true) (mb measurableSet_Iio),
       memF (fun (_ : Bool) (x : ℝ) => x) {false} (Set.mem_singleton false) (mb measurableSet_Iio)⟩
    exact not_bot_of hA (-1) 1 (by norm_num) (by norm_num) (F_empty _ (by simp))
  · exact not_bot_of tail_meas 0 1 zero_mem one_not_mem
      (F_empty _ (by ext k; simp only [Set.mem_iInter, Set.mem_Ici, Set.mem_empty_iff_false,
        iff_false, not_forall, not_le]; exact ⟨k + 1, Nat.lt_succ_self k⟩))
  · intro S
    rcases S.eq_empty_or_nonempty with hS | ⟨k, hk⟩
    · exact not_bot_of tail_meas 0 1 zero_mem one_not_mem (F_empty _ hS)
    · intro h
      have hB : MeasurableSet[F Xc S] (Xc k ⁻¹' {0}) := memF Xc S hk (mb (measurableSet_singleton 0))
      rw [← h, MeasurableSpace.measurableSet_iInf] at hB
      have := det Xc (Set.Ici (k + 1)) 0 (Function.update 0 k 1) (fun t ht => by
        simp only [Xc]
        rw [Function.update_of_ne (by rw [Set.mem_Ici] at ht; omega)]) _ (hB (k + 1))
      simp [Xc] at this
