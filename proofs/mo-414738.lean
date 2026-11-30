import OMAStatements.S_mo_414738

-- Credit: @faddat

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_414738.main) := by
  rintro ⟨S, hS, hcl, hass⟩
  apply hS
  have key : ∀ a ∈ S, a = fun _ => false := by
    intro a ha
    have hd := hcl a ha a ha
    have H := hass a ha a ha _ hd
    have h0 : a 0 = false := by
      have h2 := congrFun H 2
      simp only [OMA.S_mo_414738.padd, OMA.S_mo_414738.shift] at h2
      revert h2
      cases a 0 <;> cases a 1 <;> cases a 2 <;> simp
    have hstep : ∀ n, a (n + 1) = true → a n = true := by
      intro n
      have h3 := congrFun H (n + 3)
      simp only [OMA.S_mo_414738.padd, OMA.S_mo_414738.shift] at h3
      revert h3
      cases a n <;> cases a (n + 1) <;> cases a (n + 2) <;> cases a (n + 3) <;> simp
    funext n
    by_contra hn
    have hn' : a n = true := by simpa using hn
    have : ∀ m, a m = true → a 0 = true := by
      intro m
      induction m with
      | zero => exact id
      | succ k ih => exact fun h => ih (hstep k h)
    have := this n hn'
    rw [h0] at this
    exact Bool.false_ne_true this
  refine (Set.countable_singleton (fun _ : ℕ => false)).mono ?_
  intro a ha
  exact key a ha
