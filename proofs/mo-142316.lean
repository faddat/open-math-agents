import OMAStatements.S_mo_142316
import Mathlib

namespace OMA.P_mo_142316

abbrev SYT (k : ℕ) := {T : Fin k × Fin k ≃ Fin (k * k) // Monotone T}

def tr {k : ℕ} (T : SYT k) : SYT k :=
  ⟨(Equiv.prodComm (Fin k) (Fin k)).trans T.1, fun a b h => T.2 ⟨h.2, h.1⟩⟩

theorem tr_inv {k : ℕ} : Function.Involutive (tr (k := k)) := by
  intro T
  apply Subtype.ext
  ext x
  simp [tr]

theorem tr_ne {k : ℕ} (hk : 2 ≤ k) (T : SYT k) : tr T ≠ T := by
  intro h
  have := congrArg (fun S : SYT k => S.1 (⟨0, by omega⟩, ⟨1, by omega⟩)) h
  simp only [tr, Equiv.trans_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap] at this
  have := T.1.injective this
  simp [Prod.ext_iff] at this

end OMA.P_mo_142316

open OMA.P_mo_142316 in
theorem OMA.solution : type_of% @OMA.S_mo_142316.main := by
  intro k hk
  classical
  rw [Nat.card_eq_fintype_card]
  let σ : Equiv.Perm (SYT k) := Function.Involutive.toPerm _ tr_inv
  have h2 : σ ^ 2 = 1 := by
    ext T
    simp [σ, sq, tr_inv T]
  have hs : σ.support = Finset.univ := by
    ext T
    simp [σ, Equiv.Perm.mem_support, tr_ne hk T]
  have := Equiv.Perm.two_dvd_card_support h2
  rw [hs, Finset.card_univ] at this
  exact even_iff_two_dvd.mpr this
