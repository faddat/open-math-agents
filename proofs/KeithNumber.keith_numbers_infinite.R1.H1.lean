import OMAReductions.R_KeithNumber_keith_numbers_infinite_R1
import Mathlib

theorem OMA.solution : OMA.R_KeithNumber_keith_numbers_infinite_R1.H1 := by
  intro h hfin
  obtain ⟨N, hN⟩ := h (hfin.toFinset.card + 1)
  have h1 := Set.ncard_le_ncard (Set.inter_subset_left (t := Set.Iio N)) hfin
  rw [Set.ncard_eq_toFinset_card _ hfin] at h1
  omega
