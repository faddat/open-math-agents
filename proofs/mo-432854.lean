import OMAStatements.S_mo_432854
import Mathlib
open OMA.S_mo_432854
theorem OMA.solution : type_of% @OMA.S_mo_432854.main := by
  refine ⟨fun a a' h => ?_, fun b b' h => ?_, fun a b h => ⟨?_, ?_⟩⟩
  · funext i; fin_cases i
    · simpa [plane] using congrFun h 0
    · simpa [plane] using congrFun h 1
    · simpa [plane] using congrFun h 2
  · funext i; fin_cases i
    · simpa [line] using congrFun h 3
    · simpa [line] using congrFun h 4
  · funext i; fin_cases i
    · simpa [plane, line] using congrFun h 0
    · simpa [plane, line] using congrFun h 1
    · simpa [plane, line] using congrFun h 2
  · funext i; fin_cases i
    · simpa [plane, line] using (congrFun h 3).symm
    · simpa [plane, line] using (congrFun h 4).symm
