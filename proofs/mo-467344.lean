import OMAStatements.S_mo_467344
import Mathlib

open OMA.S_mo_467344

theorem drop_cons_of_get {row : List Entry} {i : ℕ} {x : Entry} (h : row[i]? = some x) :
    row.drop i = x :: row.drop (i + 1) := by
  rw [List.getElem?_eq_some_iff] at h
  obtain ⟨hi, rfl⟩ := h
  exact List.drop_eq_getElem_cons hi

theorem drop_nil_of_none {row : List Entry} {i : ℕ} (h : row[i]? = none) : row.drop i = [] := by
  rw [List.getElem?_eq_none_iff] at h
  exact List.drop_eq_nil_of_le h

theorem head_le {row : List Entry} (hs : row.Pairwise (fun x y => x.1 ≤ y.1)) {i : ℕ} {x : Entry}
    (h : row[i]? = some x) : ∀ z ∈ row.drop i, x.1 ≤ z.1 := by
  have hp : (row.drop i).Pairwise (fun x y : Entry => x.1 ≤ y.1) := hs.sublist (List.drop_sublist _ _)
  rw [drop_cons_of_get h] at hp ⊢
  intro z hz
  rcases List.mem_cons.1 hz with rfl | hz
  · exact le_refl _
  · exact List.rel_of_pairwise_cons hp hz

theorem merge_exists (w : ℕ) (row : List Entry) (hs : row.Pairwise (fun x y => x.1 ≤ y.1)) :
    ∀ n i j, (row.length - i) + (row.length - j) = n → ∃ hi, MergeTrace w row i j hi ∧
      hi.Perm (row.drop i ++ (row.drop j).map (includeItem w)) ∧
      hi.Pairwise (fun x y => x.1 ≤ y.1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro i j hn
  cases hx : row[i]? with
  | none =>
    cases hy : row[j]? with
    | none =>
      refine ⟨[], MergeTrace.done hx hy, ?_, List.Pairwise.nil⟩
      rw [drop_nil_of_none hx, drop_nil_of_none hy]
      simp
    | some y =>
      have hjl : j < row.length := (List.getElem?_eq_some_iff.1 hy).1
      obtain ⟨ys, ht, hp, hsrt⟩ := ih _ (by omega) i (j + 1) rfl
      refine ⟨includeItem w y :: ys, MergeTrace.right hy (by simp [hx]) ht, ?_, ?_⟩
      · rw [drop_cons_of_get hy, drop_nil_of_none hx] at *
        simp only [List.nil_append, List.map_cons] at hp ⊢
        exact List.Perm.cons _ hp
      · refine List.pairwise_cons.2 ⟨?_, hsrt⟩
        intro z hz
        rw [hp.mem_iff, drop_nil_of_none hx] at hz
        simp only [List.nil_append, List.mem_map] at hz
        obtain ⟨y', hy', rfl⟩ := hz
        have := head_le hs hy y' (by rw [drop_cons_of_get hy]; exact List.mem_cons_of_mem _ hy')
        simp only [includeItem]
        omega
  | some x =>
    have hil : i < row.length := (List.getElem?_eq_some_iff.1 hx).1
    by_cases hc : ∀ y, row[j]? = some y → x.1 ≤ w + y.1
    · obtain ⟨xs, ht, hp, hsrt⟩ := ih _ (by omega) (i + 1) j rfl
      refine ⟨x :: xs, MergeTrace.left hx hc ht, ?_, ?_⟩
      · rw [drop_cons_of_get hx]
        exact List.Perm.cons _ hp
      · refine List.pairwise_cons.2 ⟨?_, hsrt⟩
        intro z hz
        rw [hp.mem_iff, List.mem_append] at hz
        rcases hz with hz | hz
        · exact head_le hs hx z (by rw [drop_cons_of_get hx]; exact List.mem_cons_of_mem _ hz)
        · simp only [List.mem_map] at hz
          obtain ⟨y', hy', rfl⟩ := hz
          cases hy : row[j]? with
          | none => rw [drop_nil_of_none hy] at hy'; simp at hy'
          | some y =>
            have h1 := hc y hy
            have h2 := head_le hs hy y' hy'
            simp only [includeItem]
            omega
    · push_neg at hc
      obtain ⟨y, hy, hlt⟩ := hc
      have hjl : j < row.length := (List.getElem?_eq_some_iff.1 hy).1
      obtain ⟨ys, ht, hp, hsrt⟩ := ih _ (by omega) i (j + 1) rfl
      refine ⟨includeItem w y :: ys, MergeTrace.right hy ?_ ht, ?_, ?_⟩
      · intro x' hx'
        rw [hx] at hx'
        cases hx'
        exact hlt
      · rw [drop_cons_of_get hy] at *
        simp only [List.map_cons] at hp ⊢
        exact (List.Perm.cons _ hp).trans List.perm_middle.symm
      · refine List.pairwise_cons.2 ⟨?_, hsrt⟩
        intro z hz
        rw [hp.mem_iff, List.mem_append] at hz
        rcases hz with hz | hz
        · have := head_le hs hx z hz
          simp only [includeItem]
          omega
        · simp only [List.mem_map] at hz
          obtain ⟨y', hy', rfl⟩ := hz
          have := head_le hs hy y' (by rw [drop_cons_of_get hy]; exact List.mem_cons_of_mem _ hy')
          simp only [includeItem]
          omega

theorem subsets_length (ws : List ℕ) : (subsets ws).length = 2 ^ ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [subsets, List.length_append, List.length_map, ih, List.length_cons]
    ring

theorem net (ws : List ℕ) : ∃ out earlier, Network ws (out :: earlier) ∧ out.Perm (subsets ws) ∧
    out.Pairwise (fun x y => x.1 ≤ y.1) ∧ (out :: earlier).length = ws.length + 1 ∧
    ((out :: earlier).map List.length).sum = 2 ^ (ws.length + 1) - 1 := by
  induction ws with
  | nil =>
    refine ⟨[(0, [])], [], Network.seed, List.Perm.refl _, by simp, rfl, rfl⟩
  | cons w ws ih =>
    obtain ⟨lo, earlier, hn, hp, hs, hl, hsum⟩ := ih
    obtain ⟨hi, ht, hp2, hs2⟩ := merge_exists w lo hs _ 0 0 rfl
    refine ⟨hi, lo :: earlier, Network.stage hn ht, ?_, hs2, ?_, ?_⟩
    · simp only [List.drop_zero] at hp2
      exact hp2.trans (List.Perm.append hp (hp.map _))
    · simp [hl]
    · have hlo : lo.length = 2 ^ ws.length := by rw [hp.length_eq, subsets_length]
      have hhi : hi.length = 2 ^ (ws.length + 1) := by
        rw [hp2.length_eq]
        simp [hlo, pow_succ]
        ring
      rw [List.map_cons, List.sum_cons, hsum, hhi, List.length_cons]
      have : 1 ≤ 2 ^ (ws.length + 1) := Nat.one_le_two_pow
      rw [pow_succ 2 (ws.length + 1)]
      omega

theorem OMA.solution : type_of% @OMA.S_mo_467344.main := by
  intro ws _ _
  obtain ⟨out, earlier, hn, hp, hs, hl, hsum⟩ := net ws
  refine ⟨out, earlier, hn, hp, hs, ?_, hsum⟩
  intro tick
  rw [← hl]
  exact List.length_filter_le _ _
