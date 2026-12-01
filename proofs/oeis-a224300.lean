import OMAStatements.S_oeis_a224300
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a224300.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · unfold OMA.S_oeis_a224300.collatzRat
    split_ifs with h
    · revert h; norm_num [Rat.num_div_eq_of_coprime]
    · revert h; norm_num [Rat.num_div_eq_of_coprime]
