import OMAStatements.S_mo_300511
import Mathlib

open Finset Filter Topology

theorem OMA.L300511.sq_sum (d : ℕ) :
    ∀ n : ℕ, 6 * ∑ c ∈ range n, ((2 * (c : ℤ) - d) ^ 2) =
      4 * ((n : ℤ) - 1) * n * (2 * n - 1) - 12 * d * n * (n - 1) + 6 * n * (d : ℤ) ^ 2 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem OMA.L300511.choose3 (d : ℕ) : 6 * (d + 2).choose 3 = d * (d + 1) * (d + 2) := by
  have := Nat.descFactorial_eq_factorial_mul_choose (d + 2) 3
  simp [Nat.descFactorial_succ, Nat.factorial] at this
  rw [← this]
  ring

theorem OMA.L300511.base_sq (d : ℕ) :
    ∑ c : Fin (d + 1), ((2 * (c : ℤ) - d) ^ 2) = 2 * (((d + 2).choose 3 : ℕ) : ℤ) := by
  have h := OMA.L300511.sq_sum d (d + 1)
  rw [Fin.sum_univ_eq_sum_range (fun c => (2 * (c : ℤ) - d) ^ 2) (d + 1)]
  have h2 := OMA.L300511.choose3 d
  have h3 : (6 : ℤ) * (((d + 2).choose 3 : ℕ) : ℤ) = d * (d + 1) * (d + 2) := by exact_mod_cast h2
  push_cast at h
  nlinarith [h, h3]

open OMA.S_mo_300511 in
theorem OMA.L300511.ts1 {K : Type*} [CommSemiring K] (y : Fin 1 → K) (q : Fin 1 → ℕ) :
    tableauSchur 1 y q = y 0 ^ q 0 := by
  simp [tableauSchur]

theorem OMA.L300511.E2 (f : ℝ → ℝ) {ι : Type} [Fintype ι] (e : ι → ℤ)
    (hf : ∀ x : ℝ, x ≠ 0 → f x = ∑ i, x ^ (e i)) :
    OMA.S_mo_300511.euler (OMA.S_mo_300511.euler f) 1 = ∑ i, ((e i : ℝ)) ^ 2 := by
  have hne : ∀ᶠ x in 𝓝 (1 : ℝ), x ≠ 0 := eventually_ne_nhds one_ne_zero
  have hfg : f =ᶠ[𝓝 (1 : ℝ)] fun x => ∑ i, x ^ (e i) := hne.mono hf
  have hd : ∀ x : ℝ, x ≠ 0 → HasDerivAt (fun x => ∑ i, x ^ (e i))
      (∑ i, (e i : ℝ) * x ^ (e i - 1)) x := by
    intro x hx
    exact HasDerivAt.fun_sum fun i _ => hasDerivAt_zpow (e i) x (Or.inl hx)
  have h1 : OMA.S_mo_300511.euler f =ᶠ[𝓝 (1 : ℝ)] fun x => ∑ i, (e i : ℝ) * x ^ (e i) := by
    have hfd : deriv f =ᶠ[𝓝 (1 : ℝ)] deriv (fun x => ∑ i, x ^ (e i)) := hfg.deriv
    filter_upwards [hfd, hne] with x hx hx0
    unfold OMA.S_mo_300511.euler
    rw [hx, (hd x hx0).deriv, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, mul_comm x, mul_assoc, ← zpow_one_add₀ hx0]
    congr 2
    ring
  unfold OMA.S_mo_300511.euler at h1 ⊢
  rw [one_mul]
  rw [h1.deriv_eq]
  have hd2 : HasDerivAt (fun x : ℝ => ∑ i, (e i : ℝ) * x ^ (e i))
      (∑ i, (e i : ℝ) * ((e i : ℝ) * 1 ^ (e i - 1))) 1 :=
    HasDerivAt.fun_sum fun i _ => (hasDerivAt_zpow (e i) (1 : ℝ) (Or.inl one_ne_zero)).const_mul _
  rw [hd2.deriv]
  refine sum_congr rfl fun i _ => ?_
  rw [one_zpow]
  ring

open OMA.S_mo_300511 in
theorem OMA.L300511.ts2 (x : ℝ) (hx : x ≠ 0) (p : Fin 2 → ℕ) (hp : p 1 ≤ p 0) :
    tableauSchur 2 (letters x x⁻¹ 0) p =
      ∑ c : Fin (p 0 - p 1 + 1), x ^ (2 * (c : ℤ) - ((p 0 - p 1 : ℕ) : ℤ)) := by
  rw [tableauSchur]
  refine Fintype.sum_equiv (Equiv.piUnique _) _ _ (fun c => ?_)
  rw [OMA.L300511.ts1]
  simp [letters, child, Equiv.piUnique]
  have hk : ((c 0 : ℕ)) < p 0 - p 1 + 1 := (c 0).isLt
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hx]
  congr 1
  omega

open OMA.S_mo_300511 in
theorem OMA.L300511.step (x : ℝ) (r : ℕ) (p : Fin (r + 3) → ℕ) :
    tableauSchur (r + 3) (letters x x⁻¹ (r + 1)) p =
      ∑ c : Extensions p, tableauSchur (r + 2) (letters x x⁻¹ r) (child p c) := by
  rw [tableauSchur]
  refine sum_congr rfl fun c _ => ?_
  have h1 : (fun i : Fin (r + 2) => letters x x⁻¹ (r + 1) i.castSucc) = letters x x⁻¹ r := by
    funext i
    simp [letters]
  have h2 : letters x x⁻¹ (r + 1) (Fin.last (r + 2)) = 1 := by simp [letters]
  rw [h1, h2, one_pow, mul_one]

open OMA.S_mo_300511 in
theorem OMA.L300511.child_anti {n : ℕ} (p : Fin (n + 1) → ℕ) (hp : Antitone p)
    (c : Extensions p) : Antitone (child p c) := by
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  have hcj := (c j).isLt
  have h1 : p j.succ ≤ p j.castSucc := hp (Fin.castSucc_le_succ j)
  have h2 : p j.castSucc ≤ p i.succ := hp (by rw [Fin.le_def]; simp; exact hlt)
  simp only [child]
  omega

open OMA.S_mo_300511 in
theorem OMA.L300511.child_zero {n : ℕ} (p : Fin (n + 2) → ℕ) (hp : Antitone p)
    (c : Extensions p) : child p c 0 ≤ p 0 := by
  have hc := (c 0).isLt
  have h1 : p (0 : Fin (n + 1)).succ ≤ p (0 : Fin (n + 1)).castSucc := hp (Fin.castSucc_le_succ 0)
  simp only [child]
  simp only [Fin.castSucc_zero] at hc h1 ⊢
  omega

open OMA.S_mo_300511 in
theorem OMA.L300511.mult_le (d : ℕ) (r : ℕ) : ∀ q : Fin (r + 2) → ℕ, Antitone q →
    OMA.S_mo_300511.multiplicity d r q ≠ 0 → d ≤ q 0 := by
  induction r with
  | zero =>
    intro q _ h
    simp only [OMA.S_mo_300511.multiplicity] at h
    split_ifs at h with h'
    · omega
    · exact absurd rfl h
  | succ r ih =>
    intro q hq h
    simp only [OMA.S_mo_300511.multiplicity] at h
    obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact (ih _ (OMA.L300511.child_anti q hq c) hc).trans (OMA.L300511.child_zero q hq c)

open OMA.S_mo_300511 in
theorem OMA.L300511.claim (r : ℕ) : ∀ p : Fin (r + 2) → ℕ, Antitone p →
    ∃ (ι : Type) (_ : Fintype ι) (e : ι → ℤ),
      (∀ x : ℝ, x ≠ 0 → tableauSchur (r + 2) (letters x x⁻¹ r) p = ∑ i, x ^ (e i)) ∧
      ∑ i, (e i) ^ 2 = 2 * (((∑ d ∈ range (p 0 + 1),
        OMA.S_mo_300511.multiplicity d r p * (d + 2).choose 3 : ℕ)) : ℤ) := by
  induction r with
  | zero =>
    intro p hp
    refine ⟨Fin (p 0 - p 1 + 1), inferInstance, fun c => 2 * (c : ℤ) - ((p 0 - p 1 : ℕ) : ℤ),
      fun x hx => OMA.L300511.ts2 x hx p (hp (by decide)), ?_⟩
    rw [OMA.L300511.base_sq, sum_eq_single (p 0 - p 1)]
    · simp [OMA.S_mo_300511.multiplicity]
    · intro d _ hd
      simp [OMA.S_mo_300511.multiplicity, Ne.symm hd]
    · intro h
      simp only [mem_range] at h
      omega
  | succ r ih =>
    intro p hp
    have hc := fun c : Extensions p => ih (child p c) (OMA.L300511.child_anti p hp c)
    choose ι hι e he1 he2 using hc
    let _ : ∀ c, Fintype (ι c) := hι
    refine ⟨Σ c, ι c, inferInstance, fun ci => e ci.1 ci.2, ?_, ?_⟩
    · intro x hx
      rw [OMA.L300511.step, Fintype.sum_sigma]
      exact sum_congr rfl fun c _ => he1 c x hx
    · rw [Fintype.sum_sigma]
      simp_rw [he2]
      rw [← mul_sum]
      congr 1
      norm_cast
      have hm : ∀ d, OMA.S_mo_300511.multiplicity d (r + 1) p =
          ∑ c : Extensions p, OMA.S_mo_300511.multiplicity d r (child p c) := fun d => rfl
      simp_rw [hm, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun c _ => ?_
      apply sum_subset
      · intro d hd
        simp only [mem_range] at hd ⊢
        have := OMA.L300511.child_zero p hp c
        omega
      · intro d hd hd'
        simp only [mem_range, not_lt] at hd hd'
        have : OMA.S_mo_300511.multiplicity d r (child p c) = 0 := by
          by_contra hne
          have := OMA.L300511.mult_le d r _ (OMA.L300511.child_anti p hp c) hne
          omega
        rw [this, zero_mul]

theorem OMA.solution : type_of% @OMA.S_mo_300511.main := by
  intro r p hp
  obtain ⟨ι, _, e, h1, h2⟩ := OMA.L300511.claim r p hp
  rw [OMA.L300511.E2 _ e h1]
  have h3 : (∑ i, ((e i : ℝ)) ^ 2) = ((∑ i, (e i) ^ 2 : ℤ) : ℝ) := by push_cast; rfl
  rw [h3, h2]
  push_cast
  ring
