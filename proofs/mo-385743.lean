import OMAStatements.S_mo_385743
import Mathlib
def OMA.dihScale (m : ZMod 0) : DihedralGroup 0 → DihedralGroup 0
  | DihedralGroup.r i => DihedralGroup.r (m * i)
  | DihedralGroup.sr i => DihedralGroup.sr (m * i)

def OMA.dihScaleHom (m : ZMod 0) : DihedralGroup 0 →* DihedralGroup 0 where
  toFun := OMA.dihScale m
  map_one' := by
    show DihedralGroup.r (m * 0) = DihedralGroup.r 0
    rw [mul_zero]
  map_mul' := by
    rintro (a | a) (b | b) <;>
      simp [OMA.dihScale, DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr,
        DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr] <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_385743.main := by
  intro m hm
  refine ⟨OMA.dihScaleHom m, ?_, fun z => rfl, fun z => rfl⟩
  rintro (a | a) (b | b) h <;> simp [OMA.dihScaleHom, OMA.dihScale] at h ⊢
  · exact h.resolve_right hm
  · exact h.resolve_right hm
