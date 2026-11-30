import OMAStatements.S_mo_498868
import Mathlib

open Set OMA.S_mo_498868

theorem OMA.mo498868_step {X : Type*} [TopologicalSpace X] (σ : List (Set X) → Set X)
    (hσ : IsStrategy σ) (A : Set (List (Set X))) :
    ∃ B : Set (List (Set X)), (∀ q ∈ B, ∃ V p, q = V :: p ∧ p ∈ A ∧ Legal σ q) ∧
      B.PairwiseDisjoint σ ∧
      ((∀ p ∈ A, Legal σ p) → ∀ O : Set X, IsOpen O → (O ∩ ⋃ p ∈ A, σ p).Nonempty →
        (O ∩ ⋃ q ∈ B, σ q).Nonempty) := by
  let C : Set (List (Set X)) := {q | ∃ V p, q = V :: p ∧ p ∈ A ∧ Legal σ q}
  let S : Set (Set (List (Set X))) := {B | B ⊆ C ∧ B.PairwiseDisjoint σ}
  obtain ⟨B, hB⟩ := zorn_subset S (by
    intro c hcS hc
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => subset_sUnion_of_mem hs⟩
    · intro q hq
      obtain ⟨s, hs, hqs⟩ := hq
      exact (hcS hs).1 hqs
    · exact (pairwise_sUnion hc.directedOn).2 fun s hs => (hcS hs).2)
  refine ⟨B, fun q hq => hB.prop.1 hq, hB.prop.2, ?_⟩
  intro hA O hO hOA
  obtain ⟨x, hxO, hx⟩ := hOA
  simp only [mem_iUnion] at hx
  obtain ⟨p, hpA, hxp⟩ := hx
  have hpl := hA p hpA
  have hpo : IsOpen (σ p) := (hσ p hpl).1
  have hql : Legal σ ((O ∩ σ p) :: p) :=
    show Legal σ p ∧ IsOpen (O ∩ σ p) ∧ (O ∩ σ p).Nonempty ∧ O ∩ σ p ⊆ σ p from
      ⟨hpl, hO.inter hpo, ⟨x, hxO, hxp⟩, inter_subset_right⟩
  obtain ⟨-, ⟨y, hy⟩, hsub⟩ := hσ _ hql
  have hsub' : σ ((O ∩ σ p) :: p) ⊆ O ∩ σ p := hsub _ p rfl
  by_contra hne
  have hnot : (O ∩ σ p) :: p ∉ B := by
    intro hmem
    exact hne ⟨y, (hsub' hy).1, mem_biUnion hmem hy⟩
  have hins : insert ((O ∩ σ p) :: p) B ∈ S := by
    refine ⟨insert_subset ⟨_, p, rfl, hpA, hql⟩ hB.prop.1, ?_⟩
    refine hB.prop.2.insert ?_
    intro b hb _
    rw [Set.disjoint_left]
    intro z hz1 hz2
    exact hne ⟨z, (hsub' hz1).1, mem_biUnion hb hz2⟩
  apply hnot
  rw [hB.eq_of_subset hins (subset_insert _ _)]
  exact mem_insert _ _

theorem OMA.solution : type_of% @OMA.S_mo_498868.main := by
  intro X _ _ _
  rintro ⟨σ, hσ, hwin⟩
  choose F hF1 hF2 hF3 using OMA.mo498868_step σ hσ
  let A : ℕ → Set (List (Set X)) := fun n =>
    Nat.rec (motive := fun _ => Set (List (Set X))) {[]} (fun _ A => F A) n
  have hA0 : A 0 = {[]} := rfl
  have hAs : ∀ n, A (n + 1) = F (A n) := fun n => rfl
  have hleg : ∀ n, ∀ p ∈ A n, Legal σ p := by
    intro n
    induction n with
    | zero =>
      intro p hp
      rw [hA0, mem_singleton_iff] at hp
      subst hp
      exact trivial
    | succ n ih =>
      intro p hp
      rw [hAs] at hp
      obtain ⟨V, q, -, -, hl⟩ := hF1 (A n) p hp
      exact hl
  have hdisj : ∀ n, (A n).PairwiseDisjoint σ := by
    intro n
    cases n with
    | zero => rw [hA0]; exact pairwiseDisjoint_singleton _ _
    | succ n => rw [hAs]; exact hF2 _
  let W : ℕ → Set X := fun n => ⋃ p ∈ A n, σ p
  have hWo : ∀ n, IsOpen (W n) := fun n =>
    isOpen_biUnion fun p hp => (hσ p (hleg n p hp)).1
  have hden : ∀ n O, IsOpen O → (O ∩ W 0).Nonempty → (O ∩ W n).Nonempty := by
    intro n
    induction n with
    | zero => intro O _ h; exact h
    | succ n ih =>
      intro O hO h
      have := hF3 (A n) (hleg n) O hO (ih O hO h)
      simpa [W, hAs] using this
  have hW0ne : (W 0).Nonempty := by
    have := (hσ [] trivial).2.1
    simpa [W, hA0] using this
  let G : ℕ → Set X := fun n => W n ∪ (closure (W 0))ᶜ
  have hGo : ∀ n, IsOpen (G n) := fun n => (hWo n).union isClosed_closure.isOpen_compl
  have hGd : ∀ n, Dense (G n) := by
    intro n
    rw [dense_iff_inter_open]
    intro U hU hUne
    by_cases h : (U ∩ (closure (W 0))ᶜ).Nonempty
    · obtain ⟨u, hu1, hu2⟩ := h
      exact ⟨u, hu1, Or.inr hu2⟩
    · obtain ⟨u, hu⟩ := hUne
      have hucl : u ∈ closure (W 0) := by
        by_contra hc
        exact h ⟨u, hu, hc⟩
      have h1 : (U ∩ W 0).Nonempty := mem_closure_iff.1 hucl U hU hu
      obtain ⟨v, hv1, hv2⟩ := hden n U hU h1
      exact ⟨v, hv1, Or.inl hv2⟩
  have hD := dense_iInter_of_isOpen_nat hGo hGd
  obtain ⟨x, hxW0, hxG⟩ := dense_iff_inter_open.1 hD (W 0) (hWo 0) hW0ne
  have hx : ∀ n, ∃ p ∈ A n, x ∈ σ p := by
    intro n
    have h := mem_iInter.1 hxG n
    rcases h with h | h
    · simpa [W] using h
    · exact absurd (subset_closure hxW0) h
  choose P hPA hxP using hx
  have hcons : ∀ n, ∃ V, P (n + 1) = V :: P n ∧ x ∈ V := by
    intro n
    have hm : P (n + 1) ∈ F (A n) := by rw [← hAs]; exact hPA (n + 1)
    obtain ⟨V, q, heq, hqA, hl⟩ := hF1 (A n) _ hm
    have hxV : x ∈ V := (hσ _ (hleg (n + 1) _ (hPA (n + 1)))).2.2 V q heq (hxP (n + 1))
    rw [heq] at hl
    have hVq : V ⊆ σ q := hl.2.2.2
    have hq : q = P n := by
      by_contra hne
      exact Set.disjoint_left.1 (hdisj n hqA (hPA n) hne) (hVq hxV) (hxP n)
    exact ⟨V, hq ▸ heq, hxV⟩
  choose Vs hVs hxV using hcons
  have hhist : ∀ n, hist Vs n = P n := by
    intro n
    induction n with
    | zero =>
      have h0 := hPA 0
      rw [hA0, mem_singleton_iff] at h0
      rw [h0]; rfl
    | succ n ih =>
      rw [hVs n, ← ih]; rfl
  have hl : ∀ n, Legal σ (hist Vs n) := fun n => by
    rw [hhist]; exact hleg n _ (hPA n)
  have hempty := hwin Vs hl
  have hxI : x ∈ ⋂ n, Vs n := mem_iInter.2 hxV
  rw [hempty] at hxI
  exact hxI
