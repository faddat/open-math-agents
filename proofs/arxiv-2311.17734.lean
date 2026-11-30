import OMAStatements.S_arxiv_2311_17734
import Mathlib

noncomputable def vec (m : ℕ) (p : Fin m × Bool) : EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 (fun j => if j = Fin.castSucc p.1 then √(2 / 3)
    else if j = Fin.last m then (if p.2 then 1 else -1) * √(1 / 3) else 0)

theorem vec_inner (m : ℕ) (p q : Fin m × Bool) :
    inner ℝ (vec m p) (vec m q) =
      (if p.1 = q.1 then 2 / 3 else 0) + (if p.2 = q.2 then 1 / 3 else -1 / 3) := by
  have ha : √(2 / 3 : ℝ) * √(2 / 3) = 2 / 3 := Real.mul_self_sqrt (by norm_num)
  have hb : √(1 / 3 : ℝ) * √(1 / 3) = 1 / 3 := Real.mul_self_sqrt (by norm_num)
  obtain ⟨i, s⟩ := p
  obtain ⟨i', s'⟩ := q
  simp only [vec, PiLp.inner_apply, Fin.sum_univ_castSucc, Fin.castSucc_inj]
  generalize √(2 / 3 : ℝ) = a at *
  generalize √(1 / 3 : ℝ) = b at *
  have hl : ∀ k : Fin m, Fin.last m ≠ k.castSucc := fun k => (Fin.castSucc_ne_last k).symm
  simp [hl, ite_mul, mul_ite, Finset.sum_ite_eq']
  by_cases hii : i = i' <;> cases s <;> cases s' <;> simp [hii] <;> linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_17734.main := by
  intro d hd
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have hinj : Function.Injective (vec m) := by
    intro p q h
    have h1 := vec_inner m p q
    rw [← h, vec_inner m p p] at h1
    simp only [if_true] at h1
    by_cases e1 : p.1 = q.1
    · by_cases e2 : p.2 = q.2
      · exact Prod.ext e1 e2
      · rw [if_pos e1, if_neg e2] at h1
        norm_num at h1
    · rw [if_neg e1] at h1
      split_ifs at h1 <;> norm_num at h1
  refine ⟨Finset.univ.image (vec m), ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj]
    simp
    ring
  · intro x hx
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hx
    rw [norm_eq_sqrt_real_inner, vec_inner]
    simp only [if_true]
    norm_num
  · intro x hx y hy hne
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hy
    have hpq : p ≠ q := fun h => hne (h ▸ rfl)
    rw [vec_inner]
    by_cases e1 : p.1 = q.1
    · have e2 : p.2 ≠ q.2 := fun e2 => hpq (Prod.ext e1 e2)
      left
      rw [if_pos e1, if_neg e2]
      norm_num
    · rw [if_neg e1]
      by_cases e2 : p.2 = q.2
      · left
        rw [if_pos e2]
        norm_num
      · right
        rw [if_neg e2]
        norm_num
