import OMAStatements.S_arxiv_2009_10383
import Mathlib

open OMA.S_arxiv_2009_10383

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_10383.main := by
  intro M L1 L2 m g h hM hL1 hL2 hL hm hg hh t y yn
  have h1L : 0 < 1 - L1 := by linarith
  have hbdd : BddAbove (Set.range fun p : Set.Icc (0:ℝ) M × ℕ => |g p.1 p.2 - h p.1 p.2|) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨p, rfl⟩
    have a := hg.1 p.1 p.1.2 p.2
    have b := hh.1 p.1 p.1.2 p.2
    simp only [Set.mem_Icc] at a b
    rw [abs_le]; constructor <;> linarith
  have hD : ∀ x ∈ Set.Icc (0:ℝ) M, ∀ k : ℕ, |g x k - h x k| ≤ supDist M g h := by
    intro x hx k
    exact le_ciSup (f := fun p : Set.Icc (0:ℝ) M × ℕ => |g p.1 p.2 - h p.1 p.2|) hbdd (⟨x, hx⟩, k)
  have h0M : (0:ℝ) ∈ Set.Icc (0:ℝ) M := ⟨le_rfl, hM⟩
  have hD0 : 0 ≤ supDist M g h := (abs_nonneg _).trans (hD 0 h0M 0)
  have mem : ∀ G : ℝ → ℕ → ℝ, InClass M L1 L2 G → ∀ t, iter G 0 y t ∈ Set.Icc (0:ℝ) M := by
    intro G hG t
    induction t with
    | zero => exact hG.1 0 h0M _
    | succ t ih => exact hG.1 _ ih _
  have err : ∀ t, |iter g 0 y t - iter h 0 y t| ≤ supDist M g h / (1 - L1) := by
    intro t
    induction t with
    | zero =>
      exact (hD 0 h0M (y 0)).trans (le_div_self hD0 h1L (by linarith))
    | succ t ih =>
      have a1 := hg.2 _ (mem g hg t) _ (mem h hh t) (y (t + 1)) (y (t + 1))
      have a2 := hD _ (mem h hh t) (y (t + 1))
      simp only [sub_self, abs_zero, mul_zero, add_zero] at a1
      calc |iter g 0 y (t + 1) - iter h 0 y (t + 1)|
          = |g (iter g 0 y t) (y (t + 1)) - h (iter h 0 y t) (y (t + 1))| := rfl
        _ ≤ |g (iter g 0 y t) (y (t + 1)) - g (iter h 0 y t) (y (t + 1))|
            + |g (iter h 0 y t) (y (t + 1)) - h (iter h 0 y t) (y (t + 1))| := abs_sub_le _ _ _
        _ ≤ L1 * |iter g 0 y t - iter h 0 y t| + supDist M g h := add_le_add a1 a2
        _ ≤ L1 * (supDist M g h / (1 - L1)) + supDist M g h := by gcongr
        _ = supDist M g h / (1 - L1) := by field_simp; ring
  unfold f
  have key : ((yn:ℝ) - iter m 0 y t) ^ 2 - ((yn:ℝ) - iter g 0 y t) ^ 2
      - (((yn:ℝ) - iter m 0 y t) ^ 2 - ((yn:ℝ) - iter h 0 y t) ^ 2)
      = (iter g 0 y t - iter h 0 y t) * (2 * (yn:ℝ) - iter g 0 y t - iter h 0 y t) := by ring
  rw [key, abs_mul]
  have b2 : |2 * (yn:ℝ) - iter g 0 y t - iter h 0 y t| ≤ 2 * ((yn:ℝ) + M) := by
    obtain ⟨g0, g1⟩ := mem g hg t
    obtain ⟨h0, h1⟩ := mem h hh t
    have : (0:ℝ) ≤ yn := Nat.cast_nonneg _
    rw [abs_le]; constructor <;> linarith
  calc |iter g 0 y t - iter h 0 y t| * |2 * (yn:ℝ) - iter g 0 y t - iter h 0 y t|
      ≤ supDist M g h / (1 - L1) * (2 * ((yn:ℝ) + M)) :=
        mul_le_mul (err t) b2 (abs_nonneg _) (div_nonneg hD0 h1L.le)
    _ = 2 * ((yn:ℝ) + M) / (1 - L1) * supDist M g h := by ring
