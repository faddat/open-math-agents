import OMAStatements.S_mo_225872

open OMA.S_mo_225872 in
theorem sqd_eq (x y : Point) : squaredDistance x y = ‖x - y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [squaredDistance, Real.norm_eq_abs, sq_abs]

open OMA.S_mo_225872 in
def P0 : Fin 4 → Point := ![!₂[0,0,0], !₂[1,1,0], !₂[-1,0,1], !₂[0,-1,-1]]
open OMA.S_mo_225872 in
def Q0 : Fin 4 → Point := ![!₂[1,0,0], !₂[0,1,0], !₂[0,0,1], !₂[-1,-1,-1]]

open OMA.S_mo_225872 in
theorem dP (i j : Fin 4) : squaredDistance (P0 i) (P0 j) =
    ((![![0,2,2,2],![2,0,6,6],![2,6,0,6],![2,6,6,0]] : Fin 4 → Fin 4 → ℕ) i j : ℝ) := by
  fin_cases i <;> fin_cases j <;> simp [squaredDistance, P0, Fin.sum_univ_three] <;> norm_num

open OMA.S_mo_225872 in
theorem dQ (i j : Fin 4) : squaredDistance (Q0 i) (Q0 j) =
    ((![![0,2,2,6],![2,0,2,6],![2,2,0,6],![6,6,6,0]] : Fin 4 → Fin 4 → ℕ) i j : ℝ) := by
  fin_cases i <;> fin_cases j <;> simp [squaredDistance, Q0, Fin.sum_univ_three] <;> norm_num

open OMA.S_mo_225872 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_225872.main) := by
  intro h
  have hP : Function.Injective P0 := by
    intro i j hij
    by_contra hne
    have := dP i j
    rw [hij] at this
    have h0 : squaredDistance (P0 j) (P0 j) = 0 := by simp [squaredDistance]
    rw [h0] at this
    revert this
    fin_cases i <;> fin_cases j <;> simp at hne ⊢
  have hQ : Function.Injective Q0 := by
    intro i j hij
    by_contra hne
    have := dQ i j
    rw [hij] at this
    have h0 : squaredDistance (Q0 j) (Q0 j) = 0 := by simp [squaredDistance]
    rw [h0] at this
    revert this
    fin_cases i <;> fin_cases j <;> simp at hne ⊢
  have hd : distanceData P0 = distanceData Q0 := by
    have e : edgeIndices 4 = [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)] := by decide
    have h1 : distanceData P0 = Multiset.map (fun n : ℕ => (n : ℝ)) (↑[2,2,2,6,6,6] : Multiset ℕ) := by
      simp [distanceData, e, dP]
    have h2 : distanceData Q0 = Multiset.map (fun n : ℕ => (n : ℝ)) (↑[2,2,6,2,6,6] : Multiset ℕ) := by
      simp [distanceData, e, dQ]
    rw [h1, h2]
    exact congrArg _ (by decide)
  obtain ⟨σ, R, t, -, hσ⟩ := h 4 (by norm_num) P0 Q0 hP hQ hd
  have key : ∀ i j, squaredDistance (Q0 (σ i)) (Q0 (σ j)) = squaredDistance (P0 i) (P0 j) := by
    intro i j
    rw [sqd_eq, sqd_eq, hσ i, hσ j]
    have : R (P0 i) + t - (R (P0 j) + t) = R (P0 i - P0 j) := by
      rw [map_sub]; abel
    rw [this, LinearIsometryEquiv.norm_map]
  have hw : ∀ v : Fin 4, ∃ w, squaredDistance (Q0 v) (Q0 w) = 6 := by
    intro v
    fin_cases v
    · exact ⟨3, by simp [dQ]⟩
    · exact ⟨3, by simp [dQ]⟩
    · exact ⟨3, by simp [dQ]⟩
    · exact ⟨0, by simp [dQ]⟩
  obtain ⟨w, hw⟩ := hw (σ 0)
  obtain ⟨j, rfl⟩ := σ.surjective w
  rw [key, dP] at hw
  revert hw
  fin_cases j <;> simp
