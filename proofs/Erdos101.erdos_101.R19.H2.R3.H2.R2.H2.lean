import OMAReductions.R_Erdos101_erdos_101_R19_H2_R3_H2_R2
import Mathlib

-- Step Erdos101.erdos_101.R19.H2.R3.H2.R2.H2
-- Credit: @faddat

/-! Degeneracy counting. For `F ⊆ T` put `Φ F = ∑_keys min d (multiplicity of the key in F)`
over the three pair projections. Removing an element whose multiplicity in some projection is
at most `d` lowers `Φ` by at least one, so `|F| ≤ Φ F`, and `Φ T ≤ d (|A||B| + |B||C| + |C||A|)`. -/

namespace OMA.E101R19Step

open Finset

variable {β γ : Type*} [DecidableEq β] [DecidableEq γ]

/-- The potential of one projection. -/
def phi (d : ℕ) (k : β → γ) (S : Finset γ) (F : Finset β) : ℕ :=
  ∑ s ∈ S, min d (F.filter (fun u => k u = s)).card

theorem phi_mono (d : ℕ) (k : β → γ) (S : Finset γ) {F G : Finset β} (h : F ⊆ G) :
    phi d k S F ≤ phi d k S G := by
  unfold phi
  apply sum_le_sum
  intro s _
  exact min_le_min_left _ (card_le_card (filter_subset_filter _ h))

theorem phi_drop (d : ℕ) (k : β → γ) (S : Finset γ) {F : Finset β} {t : β} (ht : t ∈ F)
    (hS : k t ∈ S) (hd : (F.filter (fun u => k u = k t)).card ≤ d) :
    phi d k S (F.erase t) + 1 ≤ phi d k S F := by
  unfold phi
  rw [← add_sum_erase S _ hS, ← add_sum_erase S (fun s => min d (F.filter (fun u => k u = s)).card) hS]
  have hrest : ∑ s ∈ S.erase (k t), min d ((F.erase t).filter (fun u => k u = s)).card ≤
      ∑ s ∈ S.erase (k t), min d (F.filter (fun u => k u = s)).card := by
    apply sum_le_sum
    intro s _
    exact min_le_min_left _ (card_le_card (filter_subset_filter _ (erase_subset t F)))
  have hc : ((F.erase t).filter (fun u => k u = k t)).card + 1 =
      (F.filter (fun u => k u = k t)).card := by
    rw [filter_erase]
    exact card_erase_add_one (mem_filter.2 ⟨ht, rfl⟩)
  have h1 : min d ((F.erase t).filter (fun u => k u = k t)).card ≤
      ((F.erase t).filter (fun u => k u = k t)).card := min_le_right _ _
  have h2 : min d (F.filter (fun u => k u = k t)).card = (F.filter (fun u => k u = k t)).card :=
    min_eq_right hd
  omega

theorem phi_le (d : ℕ) (k : β → γ) (S : Finset γ) (F : Finset β) : phi d k S F ≤ d * S.card := by
  unfold phi
  calc ∑ s ∈ S, min d (F.filter (fun u => k u = s)).card ≤ ∑ _s ∈ S, d :=
        sum_le_sum fun s _ => min_le_left _ _
    _ = d * S.card := by rw [sum_const, smul_eq_mul, mul_comm]

theorem bound (d : ℕ) (T : Finset β) (k1 k2 k3 : β → γ) (S1 S2 S3 : Finset γ)
    (hk : ∀ t ∈ T, k1 t ∈ S1 ∧ k2 t ∈ S2 ∧ k3 t ∈ S3)
    (h : ∀ F ⊆ T, F.Nonempty → ∃ t ∈ F, (F.filter (fun u => k1 u = k1 t)).card ≤ d ∨
      (F.filter (fun u => k2 u = k2 t)).card ≤ d ∨ (F.filter (fun u => k3 u = k3 t)).card ≤ d) :
    T.card ≤ d * (S1.card + S2.card + S3.card) := by
  have key : ∀ n, ∀ F ⊆ T, F.card = n →
      F.card ≤ phi d k1 S1 F + phi d k2 S2 F + phi d k3 S3 F := by
    intro n
    induction n with
    | zero => intro F _ hF; omega
    | succ n ih =>
      intro F hFT hF
      have hne : F.Nonempty := by rw [← card_pos]; omega
      obtain ⟨t, ht, hor⟩ := h F hFT hne
      have hc := card_erase_add_one ht
      have hih := ih (F.erase t) ((erase_subset t F).trans hFT) (by omega)
      obtain ⟨m1, m2, m3⟩ := hk t (hFT ht)
      have e1 := phi_mono d k1 S1 (erase_subset t F)
      have e2 := phi_mono d k2 S2 (erase_subset t F)
      have e3 := phi_mono d k3 S3 (erase_subset t F)
      rcases hor with hd | hd | hd
      · have := phi_drop d k1 S1 ht m1 hd; omega
      · have := phi_drop d k2 S2 ht m2 hd; omega
      · have := phi_drop d k3 S3 ht m3 hd; omega
  have := key _ T subset_rfl rfl
  have b1 := phi_le d k1 S1 T
  have b2 := phi_le d k2 S2 T
  have b3 := phi_le d k3 S3 T
  rw [mul_add, mul_add]
  omega

end OMA.E101R19Step

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R19_H2_R3_H2_R2.H2 := by
  unfold OMA.R_Erdos101_erdos_101_R19_H2_R3_H2_R2.H2
  intro A B C T d hT h
  classical
  have hb := OMA.E101R19Step.bound d T (fun u => (u.1, u.2.1)) (fun u => (u.2.1, u.2.2))
    (fun u => (u.2.2, u.1)) (A ×ˢ B) (B ×ˢ C) (C ×ˢ A) ?_ ?_
  · rw [Finset.card_product, Finset.card_product, Finset.card_product] at hb
    refine hb.trans (Nat.mul_le_mul_left d ?_)
    nlinarith
  · intro t ht
    have := hT ht
    simp only [Finset.mem_product] at this ⊢
    tauto
  · intro F hF hne
    obtain ⟨t, ht, hor⟩ := h F hF hne
    refine ⟨t, ht, ?_⟩
    rcases hor with h1 | h1 | h1
    · left
      convert h1 using 2
      ext u
      simp [Prod.ext_iff]
    · right; left
      convert h1 using 2
      ext u
      simp [Prod.ext_iff]
    · right; right
      convert h1 using 2
      ext u
      simp [Prod.ext_iff]
