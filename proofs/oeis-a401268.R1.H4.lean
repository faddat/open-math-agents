import OMAReductions.R_oeis_a401268_R1
import Mathlib

-- Step oeis-a401268.R1.H4: the successor condition for lesser twin primes is equivalent to infinitude.

open OMA.S_oeis_a401268

theorem OMA.solution : OMA.R_oeis_a401268_R1.H4 := by
  unfold OMA.R_oeis_a401268_R1.H4
  constructor
  · intro h
    have key : ∀ a : ℕ, ∃ p, LesserTwin p ∧ 3 < p ∧ a < p := by
      intro a
      induction a with
      | zero => exact ⟨5, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
      | succ a ih =>
        obtain ⟨p, hp, hp3, hap⟩ := ih
        obtain ⟨q, hq, hqp⟩ := h p hp hp3
        refine ⟨q, hq, by omega, by omega⟩
    exact Set.infinite_of_forall_exists_gt (fun a => by
      obtain ⟨p, hp, _, hap⟩ := key a
      exact ⟨p, hp, hap⟩)
  · intro hinf p _ _
    obtain ⟨q, hq, hlt⟩ := hinf.exists_gt ((7 * p + 4) / 3)
    exact ⟨q, hq, hlt.le⟩
