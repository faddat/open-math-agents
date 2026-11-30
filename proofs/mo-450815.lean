import OMAStatements.S_mo_450815

-- Credit: @faddat

/-- The counterexample group: `S₃ × ℤ` (written multiplicatively). -/
abbrev OMA.Cex450815 : Type := Equiv.Perm (Fin 3) × Multiplicative ℤ

/-- The degree homomorphism to `ℤ`. -/
def OMA.deg450815 (g : OMA.Cex450815) : ℤ := Multiplicative.toAdd g.2

theorem OMA.deg450815_mul (g h : OMA.Cex450815) :
    OMA.deg450815 (g * h) = OMA.deg450815 g + OMA.deg450815 h := by
  simp [OMA.deg450815]

/-- The topology: a set is open iff it is empty or contains all elements of large degree. -/
abbrev OMA.top450815 : TopologicalSpace OMA.Cex450815 where
  IsOpen O := O = ∅ ∨ ∃ n : ℤ, ∀ g, n ≤ OMA.deg450815 g → g ∈ O
  isOpen_univ := Or.inr ⟨0, fun _ _ => trivial⟩
  isOpen_inter := by
    rintro s t (rfl | ⟨n, hn⟩) ht
    · left; simp
    · rcases ht with rfl | ⟨m, hm⟩
      · left; simp
      · right
        refine ⟨max n m, fun g hg => ⟨hn g ?_, hm g ?_⟩⟩
        · exact le_trans (le_max_left _ _) hg
        · exact le_trans (le_max_right _ _) hg
  isOpen_sUnion := by
    intro S hS
    by_cases h : ∃ t ∈ S, t ≠ ∅
    · obtain ⟨t, htS, hne⟩ := h
      rcases hS t htS with rfl | ⟨n, hn⟩
      · exact absurd rfl hne
      · right
        exact ⟨n, fun g hg => Set.mem_sUnion.mpr ⟨t, htS, hn g hg⟩⟩
    · left
      push Not at h
      rw [Set.sUnion_eq_empty]
      exact h

theorem OMA.contMul450815 : @ContinuousMul OMA.Cex450815 OMA.top450815 _ := by
  let _ := OMA.top450815
  refine ⟨?_⟩
  rw [continuous_def]
  intro O hO
  rcases hO with rfl | ⟨n, hn⟩
  · simp
  · rw [isOpen_prod_iff]
    intro a b hab
    set M : ℤ := max n 0 + max (-OMA.deg450815 a) 0 + max (-OMA.deg450815 b) 0 with hM
    refine ⟨{g | g = a ∨ M ≤ OMA.deg450815 g}, {g | g = b ∨ M ≤ OMA.deg450815 g},
      Or.inr ⟨M, fun g hg => Or.inr hg⟩, Or.inr ⟨M, fun g hg => Or.inr hg⟩,
      Or.inl rfl, Or.inl rfl, ?_⟩
    rintro ⟨g, h⟩ ⟨hg, hh⟩
    simp only [Set.mem_ofPred_eq] at hg hh
    show g * h ∈ O
    rcases hg with rfl | hg
    · rcases hh with rfl | hh
      · exact hab
      · apply hn
        rw [OMA.deg450815_mul]
        omega
    · rcases hh with rfl | hh
      · apply hn
        rw [OMA.deg450815_mul]
        omega
      · apply hn
        rw [OMA.deg450815_mul]
        omega

theorem OMA.t1_450815 : @T1Space OMA.Cex450815 OMA.top450815 := by
  let _ := OMA.top450815
  refine ⟨fun x => ?_⟩
  rw [← isOpen_compl_iff]
  right
  refine ⟨OMA.deg450815 x + 1, fun g hg => ?_⟩
  intro hgx
  rw [Set.mem_singleton_iff] at hgx
  subst hgx
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_450815.main) := by
  intro h
  let H : Subgroup OMA.Cex450815 := Subgroup.prod ⊥ ⊤
  have hdense : @Dense OMA.Cex450815 OMA.top450815 (H : Set OMA.Cex450815) := by
    let _ := OMA.top450815
    rw [dense_iff_inter_open]
    rintro U hU ⟨x, hx⟩
    rcases hU with rfl | ⟨n, hn⟩
    · exact absurd hx (Set.notMem_empty x)
    · refine ⟨(1, Multiplicative.ofAdd n), hn _ ?_, ?_⟩
      · simp [OMA.deg450815]
      · show (1, Multiplicative.ofAdd n) ∈ Subgroup.prod ⊥ ⊤
        simp [Subgroup.mem_prod]
  have hcomm : ∀ a ∈ H, ∀ b ∈ H, a * b = b * a := by
    rintro ⟨a1, a2⟩ ha ⟨b1, b2⟩ hb
    have ha' : a1 = 1 := by
      have : (a1, a2) ∈ Subgroup.prod ⊥ ⊤ := ha
      simpa [Subgroup.mem_prod] using this
    have hb' : b1 = 1 := by
      have : (b1, b2) ∈ Subgroup.prod ⊥ ⊤ := hb
      simpa [Subgroup.mem_prod] using this
    subst ha' hb'
    ext
    · simp
    · simp [mul_comm]
  have key := @h OMA.Cex450815 inferInstance OMA.top450815 OMA.contMul450815 OMA.t1_450815
    H hdense hcomm (Equiv.swap 0 1, 1) (Equiv.swap 1 2, 1)
  have key1 := congrArg Prod.fst key
  simp only [Prod.mk_mul_mk] at key1
  revert key1
  decide
