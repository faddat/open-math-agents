import OMAStatements.S_mo_393308
import Mathlib

namespace T393
open OMA.S_mo_393308 Finset PowerSeries

def S (n : ℕ) : Finset (Multiset ℕ) :=
  (univ : Finset (Nat.Partition n)).map ⟨Nat.Partition.parts, fun _ _ h => Nat.Partition.ext h⟩

lemma memS {n : ℕ} {s : Multiset ℕ} : s ∈ S n ↔ (∀ x ∈ s, 0 < x) ∧ s.sum = n := by
  constructor
  · intro h
    obtain ⟨p, -, rfl⟩ := Finset.mem_map.mp h
    exact ⟨fun x hx => p.parts_pos hx, p.parts_sum⟩
  · rintro ⟨h1, h2⟩
    exact Finset.mem_map.mpr ⟨⟨s, fun hx => h1 _ hx, h2⟩, Finset.mem_univ _, rfl⟩

lemma sum_partitions {n : ℕ} (F : Multiset ℕ → ℚ) :
    ∑ p : Nat.Partition n, F p.parts = ∑ s ∈ S n, F s := by
  rw [S, Finset.sum_map]
  rfl

lemma z_mono {M M' : ℕ} {s : Multiset ℕ} (hs : ∀ x ∈ s, x ≤ M) (hM : M ≤ M') :
    z M' s = z M s := by
  unfold z
  symm
  apply Finset.prod_subset (Finset.Icc_subset_Icc le_rfl hM)
  intro t ht ht'
  have htM : M < t := by
    simp only [Finset.mem_Icc, not_and, not_le] at ht ht'
    exact ht' ht.1
  have hc : s.count t = 0 := Multiset.count_eq_zero.mpr (fun h => by
    have := hs t h
    omega)
  simp [factor, hc]

lemma z_pos (N : ℕ) (s : Multiset ℕ) : 0 < z N s := by
  unfold z factor
  apply Finset.prod_pos
  intro r hr
  have : 1 ≤ r := (Finset.mem_Icc.mp hr).1
  have h1 : (0:ℚ) < r := by exact_mod_cast this
  have h2 : (0:ℚ) < (s.count r).factorial := by exact_mod_cast Nat.factorial_pos _
  positivity

noncomputable def Z (s : Multiset ℕ) : ℚ := z s.sum s

lemma Z_pos (s : Multiset ℕ) : 0 < Z s := z_pos _ _

lemma Z_erase {s : Multiset ℕ} (hpos : ∀ x ∈ s, 0 < x) {r : ℕ} (hr : r ∈ s) :
    Z s = r * (s.count r) * Z (s.erase r) := by
  have hsum : r + (s.erase r).sum = s.sum := Multiset.sum_erase hr
  have hle : ∀ x ∈ s.erase r, x ≤ s.sum := fun x hx =>
    (Multiset.le_sum_of_mem hx).trans (by omega)
  unfold Z
  rw [← z_mono (M := (s.erase r).sum) (M' := s.sum) (fun x hx => Multiset.le_sum_of_mem hx)
    (by omega)]
  have hrI : r ∈ Finset.Icc 1 s.sum :=
    Finset.mem_Icc.mpr ⟨hpos r hr, Multiset.le_sum_of_mem hr⟩
  unfold z
  rw [← Finset.mul_prod_erase _ _ hrI, ← Finset.mul_prod_erase _ _ hrI]
  have hrest : ∏ x ∈ (Finset.Icc 1 s.sum).erase r, factor x (s.count x)
      = ∏ x ∈ (Finset.Icc 1 s.sum).erase r, factor x ((s.erase r).count x) := by
    refine Finset.prod_congr rfl (fun x hx => ?_)
    rw [Multiset.count_erase_of_ne (Finset.ne_of_mem_erase hx)]
  rw [hrest, Multiset.count_erase_self]
  have hc : 0 < s.count r := Multiset.count_pos.mpr hr
  obtain ⟨c, hc'⟩ : ∃ c, s.count r = c + 1 := ⟨s.count r - 1, by omega⟩
  rw [hc', show c + 1 - 1 = c by omega]
  unfold factor
  rw [pow_succ, Nat.factorial_succ]
  push_cast
  ring

noncomputable def G (w : ℚ) (n : ℕ) : ℚ := ∑ s ∈ S n, w ^ s.card / Z s

lemma G_rec (w : ℚ) (n : ℕ) :
    n * G w n = w * ∑ k ∈ Finset.range n, G w k := by
  have step1 : ∀ s ∈ S n, (n : ℚ) * (w ^ s.card / Z s)
      = ∑ r ∈ s.toFinset, w * (w ^ (s.erase r).card / Z (s.erase r)) := by
    intro s hs
    obtain ⟨hpos, hsum⟩ := memS.mp hs
    have hn : (n : ℚ) = ∑ r ∈ s.toFinset, (s.count r : ℚ) * r := by
      rw [← hsum, Finset.sum_multiset_count]
      push_cast
      simp [nsmul_eq_mul]
    rw [hn, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun r hr => ?_)
    have hr' := Multiset.mem_toFinset.mp hr
    rw [Z_erase hpos hr', Multiset.card_erase_of_mem hr']
    obtain ⟨c, hcard⟩ : ∃ c, s.card = c + 1 := ⟨s.card - 1, by
      have := Multiset.card_pos_iff_exists_mem.mpr ⟨r, hr'⟩
      omega⟩
    have hZ := Z_pos (s.erase r)
    have hc : (0 : ℚ) < s.count r := by exact_mod_cast Multiset.count_pos.mpr hr'
    have hr0 : (0 : ℚ) < r := by exact_mod_cast hpos r hr'
    rw [hcard, Nat.pred_eq_sub_one, Nat.add_sub_cancel, pow_succ]
    field_simp
  unfold G
  rw [Finset.mul_sum, Finset.sum_congr rfl step1, Finset.sum_sigma']
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun x _ => ⟨n - x.2, x.1.erase x.2⟩) (fun y _ => ⟨(n - y.1) ::ₘ y.2, n - y.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_sigma] at hx ⊢
    obtain ⟨hs, hr⟩ := hx
    obtain ⟨hpos, hsum⟩ := memS.mp hs
    have hr' := Multiset.mem_toFinset.mp hr
    have h1 := Multiset.sum_erase hr'
    have h2 := hpos _ hr'
    dsimp only
    refine ⟨Finset.mem_range.mpr (by omega), memS.mpr ⟨fun y hy => hpos y (Multiset.mem_of_mem_erase hy), by omega⟩⟩
  · intro y hy
    rw [Finset.mem_sigma] at hy ⊢
    obtain ⟨hk, ht⟩ := hy
    obtain ⟨hpos, hsum⟩ := memS.mp ht
    have hk' := Finset.mem_range.mp hk
    refine ⟨memS.mpr ⟨?_, ?_⟩, Multiset.mem_toFinset.mpr (Multiset.mem_cons_self _ _)⟩
    · intro x hx
      rcases Multiset.mem_cons.mp hx with h | h
      · omega
      · exact hpos x h
    · rw [Multiset.sum_cons]
      omega
  · intro x hx
    rw [Finset.mem_sigma] at hx
    obtain ⟨hs, hr⟩ := hx
    obtain ⟨hpos, hsum⟩ := memS.mp hs
    have hr' := Multiset.mem_toFinset.mp hr
    have hle := Multiset.le_sum_of_mem hr'
    have e : n - (n - x.2) = x.2 := by omega
    simp only [e, Multiset.cons_erase hr']
  · intro y hy
    rw [Finset.mem_sigma] at hy
    have hk' := Finset.mem_range.mp hy.1
    have e : n - (n - y.1) = y.1 := by omega
    simp only [Multiset.erase_cons_head, e]
  · intro x _
    rfl


lemma S_zero : S 0 = {0} := by
  ext s
  rw [memS, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    apply Multiset.eq_zero_of_forall_notMem
    intro x hx
    have := Multiset.le_sum_of_mem hx
    have := h1 x hx
    omega
  · rintro rfl
    simp

lemma G_zero (w : ℚ) : G w 0 = 1 := by
  rw [G, S_zero, Finset.sum_singleton]
  simp [Z, z]

lemma G_closed (w : ℚ) (n : ℕ) : G w n * n.factorial = ∏ i ∈ Finset.range n, (w + i) := by
  induction n with
  | zero => simp [G_zero]
  | succ n ih =>
    have h1 := G_rec w (n + 1)
    have h2 := G_rec w n
    rw [Finset.sum_range_succ, mul_add, ← h2] at h1
    rw [Finset.prod_range_succ, ← ih, Nat.factorial_succ]
    push_cast at h1 ⊢
    linear_combination (n.factorial : ℚ) * h1

lemma part_pos {n : ℕ} (p : Nat.Partition n) (i : Idx p) : 0 < part p i :=
  p.parts_pos (Multiset.mem_toList.mp (List.get_mem ..))

lemma sum_part {n : ℕ} (p : Nat.Partition n) : ∑ i, part p i = n := by
  rw [← List.sum_ofFn]
  change (List.ofFn p.parts.toList.get).sum = n
  rw [List.ofFn_get, ← Multiset.sum_coe, Multiset.coe_toList, p.parts_sum]

lemma prod_inv {n : ℕ} (p : Nat.Partition n) (t : Finset (Idx p)) :
    ∏ i ∈ t, (invOneSubPow ℚ (part p i)).val = (invOneSubPow ℚ (∑ i ∈ t, part p i)).val := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [invOneSubPow_zero]
  | insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, invOneSubPow_add, Units.val_mul]

lemma wsum {n d : ℕ} (p : Nat.Partition n) (hn : 0 < n) :
    ∑ a : Alloc p d, weight p a = ((n - 1 + d).choose (n - 1) : ℚ) := by
  classical
  unfold weight
  have hc : ∀ (i : Idx p) (k : ℕ), coeff k (invOneSubPow ℚ (part p i)).val
      = ((part p i - 1 + k).choose (part p i - 1) : ℚ) := by
    intro i k
    rw [invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos (S := ℚ) (h := part_pos p i), coeff_mk]
  have e : ∀ a : Alloc p d, ∏ i, ((part p i - 1 + a.val i).choose (part p i - 1) : ℚ)
      = ∏ i, coeff (a.val i) (invOneSubPow ℚ (part p i)).val := fun a => by simp only [hc]
  rw [Finset.sum_congr rfl (fun a _ => e a),
    Finset.sum_coe_sort (allocations p d)
      (fun a => ∏ i, coeff (a i) (invOneSubPow ℚ (part p i)).val),
    allocations, ← coeff_prod, prod_inv, sum_part,
    invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos (S := ℚ) (h := hn), coeff_mk]

lemma p1 : mobius * (1 - X) = X := by
  have h : (invOneSubPow ℚ 1).val * (1 - X) = 1 := by
    have := (invOneSubPow ℚ 1).val_inv
    rwa [invOneSubPow_inv_eq_one_sub_pow, pow_one] at this
  rw [mobius, mul_assoc, h, mul_one]

lemma pow_val (r : ℕ) : ((invOneSubPow ℚ 1).val) ^ r = (invOneSubPow ℚ r).val := by
  induction r with
  | zero => simp [invOneSubPow_zero]
  | succ r ih => rw [pow_succ, ih, invOneSubPow_add, Units.val_mul]

lemma p2 (r j : ℕ) (hr : 0 < r) :
    coeff j (mobius ^ r) = if r ≤ j then ((j - 1).choose (r - 1) : ℚ) else 0 := by
  rw [mobius, mul_pow, pow_val, coeff_X_pow_mul',
    invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos (S := ℚ) (h := hr), coeff_mk]
  split_ifs with h
  · rw [show r - 1 + (j - r) = j - 1 by omega]
  · rfl

lemma p3 (n d : ℕ) (f : Profile n) (g : Profile (n + d)) :
    projection (transform d f) g =
      (∑ p : Nat.Partition n, f p * ∑ a : Alloc p d,
        weight p a * g (shape p a) * density (shape p a)) / hall g g := by
  unfold projection
  congr 1
  unfold hall transform
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  have e : ∀ q : Nat.Partition (n + d),
      f p * (if shape p a = q then weight p a else 0) * g q * (2 ^ q.parts.card * z (n + d) q.parts)
        = if shape p a = q then f p * (weight p a * g (shape p a) * density (shape p a)) else 0 := by
    intro q
    split_ifs with h
    · subst h
      unfold density
      ring
    · simp
  rw [Finset.sum_congr rfl (fun q _ => e q), Finset.sum_ite_eq]
  simp


lemma zZ {N : ℕ} (q : Nat.Partition N) : z N q.parts = Z q.parts := by
  rw [Z, q.parts_sum]

lemma G_part (w : ℚ) (m : ℕ) : G w m = ∑ q : Nat.Partition m, w ^ q.parts.card / Z q.parts := by
  rw [G]
  exact (sum_partitions (fun s => w ^ s.card / Z s)).symm

lemma shape_card {n d : ℕ} (p : Nat.Partition n) (a : Alloc p d) :
    (shape p a).parts.card = p.parts.card := by
  simp [shape, Idx]

lemma dfac (m : ℕ) : (((2 * m - 1).doubleFactorial : ℕ) : ℚ)
    = 2 ^ m * ∏ i ∈ Finset.range m, ((1 / 2 : ℚ) + i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : (2 * (m + 1) - 1).doubleFactorial = (2 * m + 1) * (2 * m - 1).doubleFactorial := by
      rcases m with _ | k
      · rfl
      · rw [show 2 * (k + 1 + 1) - 1 = (2 * k + 1) + 2 by omega, Nat.doubleFactorial_add_two,
          show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
        ring
    rw [e, Finset.prod_range_succ]
    push_cast
    rw [ih]
    ring

lemma rowG (m : ℕ) : rowScale m * G (1 / 2) m = (((2 * m - 1).doubleFactorial : ℕ) : ℚ) := by
  rw [rowScale, dfac, ← G_closed]
  ring

lemma prod_two (m : ℕ) : ∏ i ∈ Finset.range m, ((2 : ℚ) + i) = ((m + 1).factorial : ℚ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ (m + 1)]
    push_cast
    ring

lemma colG (m : ℕ) : (m.factorial : ℚ) * G 2 m = ((m + 1).factorial : ℚ) := by
  rw [← prod_two, ← G_closed]
  ring

lemma p4 (n d : ℕ) (hn : 0 < n) :
    projection (transform d (row n)) (row (n + d)) =
      ((n + d - 1).choose (n - 1) : ℚ) * Nat.doubleFactorial (2 * n - 1) /
        Nat.doubleFactorial (2 * (n + d) - 1) := by
  rw [p3]
  have hrd : ∀ q : Nat.Partition (n + d),
      row (n + d) q * (2 ^ q.parts.card * z (n + d) q.parts) = rowScale (n + d) := by
    intro q
    unfold row
    have := z_pos (n + d) q.parts
    field_simp
  have hsum_row : ∀ m, ∑ q : Nat.Partition m, row m q = rowScale m * G (1 / 2) m := by
    intro m
    rw [G_part, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    unfold row
    rw [zZ, one_div_pow]
    have := Z_pos q.parts
    field_simp
  have hC : ∀ p : Nat.Partition n, ∑ a : Alloc p d, weight p a = ((n + d - 1).choose (n - 1) : ℚ) := by
    intro p
    rw [wsum p hn, show n - 1 + d = n + d - 1 by omega]
  have hnum : ∑ p : Nat.Partition n, row n p * ∑ a : Alloc p d,
      weight p a * row (n + d) (shape p a) * density (shape p a)
        = rowScale (n + d) * ((n + d - 1).choose (n - 1) : ℚ) * (rowScale n * G (1 / 2) n) := by
    rw [← hsum_row, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    simp only [density, mul_assoc, hrd]
    rw [← Finset.sum_mul, hC]
    ring
  have hhall : hall (row (n + d)) (row (n + d)) = rowScale (n + d) * (rowScale (n + d) * G (1 / 2) (n + d)) := by
    unfold hall
    simp only [mul_assoc, hrd]
    rw [← hsum_row, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    ring
  rw [hnum, hhall, rowG, rowG]
  have h1 : (0 : ℚ) < rowScale (n + d) := by unfold rowScale; positivity
  have h2 : (0 : ℚ) < (((2 * (n + d) - 1).doubleFactorial : ℕ) : ℚ) := by
    exact_mod_cast Nat.doubleFactorial_pos _
  field_simp

lemma p5 (n d : ℕ) (hn : 0 < n) :
    projection (transform d (col n)) (col (n + d)) =
      (-1:ℚ) ^ (n + (n + d)) * ((n + d - 1).choose (n - 1) : ℚ) * (n + 1).factorial /
        (n + d + 1).factorial := by
  rw [p3]
  have hcd : ∀ q : Nat.Partition (n + d),
      col (n + d) q * (2 ^ q.parts.card * z (n + d) q.parts)
        = (-1:ℚ) ^ (n + d + q.parts.card) * (n + d).factorial * 2 ^ q.parts.card := by
    intro q
    unfold col
    have := z_pos (n + d) q.parts
    field_simp
  have hC : ∀ p : Nat.Partition n, ∑ a : Alloc p d, weight p a = ((n + d - 1).choose (n - 1) : ℚ) := by
    intro p
    rw [wsum p hn, show n - 1 + d = n + d - 1 by omega]
  have hsq : ∀ k : ℕ, ((-1:ℚ) ^ k) * (-1) ^ k = 1 := by
    intro k
    rw [← mul_pow]
    norm_num
  have hnum : ∑ p : Nat.Partition n, col n p * ∑ a : Alloc p d,
      weight p a * col (n + d) (shape p a) * density (shape p a)
        = (-1:ℚ) ^ (n + (n + d)) * ((n + d - 1).choose (n - 1) : ℚ) * (n + d).factorial *
          ((n.factorial : ℚ) * G 2 n) := by
    rw [G_part, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    simp only [density, mul_assoc, hcd]
    simp only [shape_card]
    rw [← Finset.sum_mul, hC]
    unfold col
    rw [zZ]
    have key : (-1:ℚ) ^ (n + p.parts.card) * (-1) ^ (n + d + p.parts.card) = (-1) ^ (n + (n + d)) := by
      rw [← pow_add, show n + p.parts.card + (n + d + p.parts.card)
        = n + (n + d) + 2 * p.parts.card by ring, pow_add, pow_mul]
      norm_num
    linear_combination ((n.factorial : ℚ) * ((n + d - 1).choose (n - 1) : ℚ) *
      (n + d).factorial * 2 ^ p.parts.card / Z p.parts) * key
  have hhall : hall (col (n + d)) (col (n + d))
      = ((n + d).factorial : ℚ) * (((n + d).factorial : ℚ) * G 2 (n + d)) := by
    unfold hall
    rw [G_part, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [mul_assoc, hcd]
    unfold col
    rw [zZ]
    linear_combination (((n + d).factorial : ℚ) * (n + d).factorial * 2 ^ q.parts.card /
      Z q.parts) * hsq (n + d + q.parts.card)
  rw [hnum, hhall, colG, colG]
  have h1 : (0 : ℚ) < (n + d).factorial := by exact_mod_cast Nat.factorial_pos _
  have h2 : (0 : ℚ) < (n + d + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  field_simp

end T393

theorem OMA.solution : type_of% @OMA.S_mo_393308.main :=
  ⟨T393.p1, T393.p2, T393.p3, T393.p4, T393.p5⟩
