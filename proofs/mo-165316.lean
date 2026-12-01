import OMAStatements.S_mo_165316
import Mathlib

/-! Counterexample: SL(2,3) × ℤ. The subgroup C6 × ℤ is an abelian maximal subgroup, since every
element of SL(2,3) outside C6 generates SL(2,3) together with C6, while -1 lies in the second derived
subgroup of SL(2,3). -/

namespace OMA.mo165316

open scoped commutatorElement

abbrev S := Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)

def cc : S := ⟨!![2, 2; 0, 2], by decide⟩
def ea : S := ⟨!![0, 1; 2, 0], by decide⟩
def eb : S := ⟨!![0, 1; 2, 1], by decide⟩
def ed : S := ⟨!![0, 1; 2, 2], by decide⟩
def neg : S := ⟨!![2, 0; 0, 2], by decide⟩

def L : Finset S :=
  {1, cc, ⟨!![1, 2; 0, 1], by decide⟩, neg, ⟨!![1, 1; 0, 1], by decide⟩,
    ⟨!![2, 1; 0, 2], by decide⟩}

lemma L_mul : ∀ a ∈ L, ∀ b ∈ L, a * b ∈ L := by decide +kernel
lemma L_inv : ∀ a ∈ L, a⁻¹ ∈ L := by decide +kernel
lemma L_comm : ∀ a ∈ L, ∀ b ∈ L, a * b = b * a := by decide +kernel

def C6 : Subgroup S where
  carrier := {x | x ∈ L}
  mul_mem' := fun ha hb => L_mul _ ha _ hb
  one_mem' := by decide +kernel
  inv_mem' := fun ha => L_inv _ ha

def step (s : S) (T : Finset S) : Finset S := T ∪ T.image (· * cc) ∪ T.image (· * s)

lemma key : ∀ s : S, s ∉ L → (step s)^[6] {1} = Finset.univ := by decide +kernel

lemma comm_eq : (ea * eb * ea⁻¹ * eb⁻¹) * (ea * ed * ea⁻¹ * ed⁻¹) * (ea * eb * ea⁻¹ * eb⁻¹)⁻¹ *
    (ea * ed * ea⁻¹ * ed⁻¹)⁻¹ = neg := by decide +kernel

lemma neg_ne : neg ≠ 1 := by decide +kernel

lemma ea_notin : ea ∉ L := by decide +kernel

lemma iter_mem {G : Type*} [Group G] (H : Subgroup G) (φ : S →* G) (s : S)
    (hc : φ cc ∈ H) (hs : φ s ∈ H) : ∀ n : ℕ, ∀ y ∈ (step s)^[n] {1}, φ y ∈ H := by
  intro n
  induction n with
  | zero =>
    intro y hy
    simp only [Function.iterate_zero, id, Finset.mem_singleton] at hy
    subst hy
    simp [H.one_mem]
  | succ n ih =>
    intro y hy
    rw [Function.iterate_succ_apply'] at hy
    simp only [step, Finset.mem_union, Finset.mem_image] at hy
    rcases hy with (hy | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩
    · exact ih y hy
    · rw [map_mul]; exact H.mul_mem (ih t ht) hc
    · rw [map_mul]; exact H.mul_mem (ih t ht) hs

universe u

lemma counter : ∃ M : Subgroup (ULift.{u} (S × Multiplicative ℤ)), IsCoatom M ∧
    IsMulCommutative M ∧ derivedSeries (ULift.{u} (S × Multiplicative ℤ)) 2 ≠ ⊥ := by
  let G := ULift.{u} (S × Multiplicative ℤ)
  let φ : S →* G :=
    { toFun := fun y => ULift.up (y, 1)
      map_one' := rfl
      map_mul' := fun x y => by apply ULift.ext; apply Prod.ext <;> rfl }
  have hφ : ∀ y, (φ y).down = (y, 1) := fun _ => rfl
  let M : Subgroup G :=
    { carrier := {x | x.down.1 ∈ L}
      mul_mem' := fun ha hb => L_mul _ ha _ hb
      one_mem' := by show (1 : S) ∈ L; decide +kernel
      inv_mem' := fun ha => L_inv _ ha }
  have hmemM : ∀ x : G, x ∈ M ↔ x.down.1 ∈ L := fun x => Iff.rfl
  have hcoat : IsCoatom M := by
    refine ⟨fun htop => ?_, fun H hH => ?_⟩
    · have : φ ea ∈ M := htop ▸ Subgroup.mem_top _
      exact ea_notin ((hmemM _).1 this)
    · obtain ⟨g, hgH, hgM⟩ := SetLike.exists_of_lt hH
      have hgL : g.down.1 ∉ L := fun h' => hgM ((hmemM g).2 h')
      have h1z : ∀ z : Multiplicative ℤ, (ULift.up ((1 : S), z) : G) ∈ H := fun z =>
        hH.le ((hmemM _).2 (by show (1 : S) ∈ L; decide +kernel))
      have hs : φ g.down.1 ∈ H := by
        have := H.mul_mem hgH (H.inv_mem (h1z g.down.2))
        convert this using 1
        apply ULift.ext
        apply Prod.ext
        · change g.down.1 = g.down.1 * (1 : S)⁻¹
          simp
        · change (1 : Multiplicative ℤ) = g.down.2 * g.down.2⁻¹
          simp
      have hc : φ cc ∈ H := hH.le ((hmemM _).2 (by show cc ∈ L; decide +kernel))
      have hall : ∀ y : S, φ y ∈ H := fun y =>
        iter_mem H φ _ hc hs 6 y (by rw [key _ hgL]; exact Finset.mem_univ _)
      rw [eq_top_iff]
      intro x _
      have hx : x = φ x.down.1 * ULift.up ((1 : S), x.down.2) := by
        apply ULift.ext
        apply Prod.ext
        · change x.down.1 = x.down.1 * 1
          simp
        · change x.down.2 = 1 * x.down.2
          simp
      rw [hx]
      exact H.mul_mem (hall _) (h1z _)
  have hcomm : IsMulCommutative M := by
    refine ⟨⟨fun a b => ?_⟩⟩
    apply Subtype.ext
    apply ULift.ext
    apply Prod.ext
    · exact L_comm _ ((hmemM _).1 a.2) _ ((hmemM _).1 b.2)
    · exact mul_comm _ _
  refine ⟨M, hcoat, hcomm, fun h2 => ?_⟩
  have hmem : φ neg ∈ derivedSeries G 2 := by
    have : φ neg = ⁅⁅φ ea, φ eb⁆, ⁅φ ea, φ ed⁆⁆ := by
      rw [← comm_eq]; simp only [commutatorElement_def, map_mul, map_inv]
    rw [this]
    simp only [derivedSeries_succ, derivedSeries_zero]
    exact Subgroup.commutator_mem_commutator
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
  rw [h2, Subgroup.mem_bot] at hmem
  have := congrArg (fun y : G => y.down.1) hmem
  exact neg_ne this

end OMA.mo165316

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_165316.main) := by
  intro h
  obtain ⟨M, h1, h2, h3⟩ := OMA.mo165316.counter
  exact h3 (h _ ⟨M, h1, h2⟩).2
