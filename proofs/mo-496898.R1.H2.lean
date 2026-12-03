import OMAReductions.R_mo_496898_R1
import Mathlib

/-!
# Step `mo-496898.R1.H2`

The residues `(n + 2)! mod p` lie in `{0} ∪ {m! mod p : 2 ≤ m < p}` (for `n + 2 ≥ p` the
factorial is divisible by `p`), a set of at most `p - 1` residues, so some residue is missed.
-/

theorem OMA.solution : OMA.R_mo_496898_R1.H2 := by
  intro p hp
  have hp2 := hp.two_le
  set V : Finset ℕ := insert 0 ((Finset.Ico 2 p).image (fun m => m.factorial % p)) with hV
  have hcard : V.card < (Finset.range p).card := by
    rw [Finset.card_range]
    calc V.card ≤ ((Finset.Ico 2 p).image (fun m => m.factorial % p)).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ (Finset.Ico 2 p).card + 1 := by
          have := Finset.card_image_le (s := Finset.Ico 2 p) (f := fun m => m.factorial % p)
          omega
      _ < p := by rw [Nat.card_Ico]; omega
  obtain ⟨c, hc, hcV⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  rw [Finset.mem_range] at hc
  refine ⟨⟨c, hc⟩, fun n hn => hcV ?_⟩
  simp only at hn
  rw [← hn, hV, Finset.mem_insert, Finset.mem_image]
  rcases Nat.lt_or_ge (n + 2) p with hlt | hge
  · exact Or.inr ⟨n + 2, Finset.mem_Ico.mpr ⟨by omega, hlt⟩, rfl⟩
  · left
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_factorial (by omega) hge)
