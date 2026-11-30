import OMAReductions.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Step Erdos1135.erdos_1135.R2.H1.R1.H1.R1.H1.R1.H1.R1.H2: each listed class mod 16384 descends; the iterates are linear in n / 16384.

theorem OMA.E1135o6H2x990213.c2331 (T : ℕ → ℕ) (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (n : ℕ) (hn : 2048 < n) (h : n % 16384 = 2331) : ∃ k : ℕ, T^[k] n < n := by
  obtain ⟨q, rfl⟩ : ∃ q, n = 16384 * q + 2331 := ⟨n / 16384, by omega⟩
  have e0 : T^[0] (16384 * q + 2331) = 16384 * q + 2331 := rfl
  have e1 : T^[1] (16384 * q + 2331) = 24576 * q + 3497 := by
    rw [Function.iterate_succ_apply', e0, hT]; split_ifs <;> omega
  have e2 : T^[2] (16384 * q + 2331) = 36864 * q + 5246 := by
    rw [Function.iterate_succ_apply', e1, hT]; split_ifs <;> omega
  have e3 : T^[3] (16384 * q + 2331) = 18432 * q + 2623 := by
    rw [Function.iterate_succ_apply', e2, hT]; split_ifs <;> omega
  have e4 : T^[4] (16384 * q + 2331) = 27648 * q + 3935 := by
    rw [Function.iterate_succ_apply', e3, hT]; split_ifs <;> omega
  have e5 : T^[5] (16384 * q + 2331) = 41472 * q + 5903 := by
    rw [Function.iterate_succ_apply', e4, hT]; split_ifs <;> omega
  have e6 : T^[6] (16384 * q + 2331) = 62208 * q + 8855 := by
    rw [Function.iterate_succ_apply', e5, hT]; split_ifs <;> omega
  have e7 : T^[7] (16384 * q + 2331) = 93312 * q + 13283 := by
    rw [Function.iterate_succ_apply', e6, hT]; split_ifs <;> omega
  have e8 : T^[8] (16384 * q + 2331) = 139968 * q + 19925 := by
    rw [Function.iterate_succ_apply', e7, hT]; split_ifs <;> omega
  have e9 : T^[9] (16384 * q + 2331) = 209952 * q + 29888 := by
    rw [Function.iterate_succ_apply', e8, hT]; split_ifs <;> omega
  have e10 : T^[10] (16384 * q + 2331) = 104976 * q + 14944 := by
    rw [Function.iterate_succ_apply', e9, hT]; split_ifs <;> omega
  have e11 : T^[11] (16384 * q + 2331) = 52488 * q + 7472 := by
    rw [Function.iterate_succ_apply', e10, hT]; split_ifs <;> omega
  have e12 : T^[12] (16384 * q + 2331) = 26244 * q + 3736 := by
    rw [Function.iterate_succ_apply', e11, hT]; split_ifs <;> omega
  have e13 : T^[13] (16384 * q + 2331) = 13122 * q + 1868 := by
    rw [Function.iterate_succ_apply', e12, hT]; split_ifs <;> omega
  exact ⟨13, by rw [e13]; omega⟩

theorem OMA.E1135o6H2x990213.c10523 (T : ℕ → ℕ) (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (n : ℕ) (hn : 2048 < n) (h : n % 16384 = 10523) : ∃ k : ℕ, T^[k] n < n := by
  obtain ⟨q, rfl⟩ : ∃ q, n = 16384 * q + 10523 := ⟨n / 16384, by omega⟩
  have e0 : T^[0] (16384 * q + 10523) = 16384 * q + 10523 := rfl
  have e1 : T^[1] (16384 * q + 10523) = 24576 * q + 15785 := by
    rw [Function.iterate_succ_apply', e0, hT]; split_ifs <;> omega
  have e2 : T^[2] (16384 * q + 10523) = 36864 * q + 23678 := by
    rw [Function.iterate_succ_apply', e1, hT]; split_ifs <;> omega
  have e3 : T^[3] (16384 * q + 10523) = 18432 * q + 11839 := by
    rw [Function.iterate_succ_apply', e2, hT]; split_ifs <;> omega
  have e4 : T^[4] (16384 * q + 10523) = 27648 * q + 17759 := by
    rw [Function.iterate_succ_apply', e3, hT]; split_ifs <;> omega
  have e5 : T^[5] (16384 * q + 10523) = 41472 * q + 26639 := by
    rw [Function.iterate_succ_apply', e4, hT]; split_ifs <;> omega
  have e6 : T^[6] (16384 * q + 10523) = 62208 * q + 39959 := by
    rw [Function.iterate_succ_apply', e5, hT]; split_ifs <;> omega
  have e7 : T^[7] (16384 * q + 10523) = 93312 * q + 59939 := by
    rw [Function.iterate_succ_apply', e6, hT]; split_ifs <;> omega
  have e8 : T^[8] (16384 * q + 10523) = 139968 * q + 89909 := by
    rw [Function.iterate_succ_apply', e7, hT]; split_ifs <;> omega
  have e9 : T^[9] (16384 * q + 10523) = 209952 * q + 134864 := by
    rw [Function.iterate_succ_apply', e8, hT]; split_ifs <;> omega
  have e10 : T^[10] (16384 * q + 10523) = 104976 * q + 67432 := by
    rw [Function.iterate_succ_apply', e9, hT]; split_ifs <;> omega
  have e11 : T^[11] (16384 * q + 10523) = 52488 * q + 33716 := by
    rw [Function.iterate_succ_apply', e10, hT]; split_ifs <;> omega
  have e12 : T^[12] (16384 * q + 10523) = 26244 * q + 16858 := by
    rw [Function.iterate_succ_apply', e11, hT]; split_ifs <;> omega
  have e13 : T^[13] (16384 * q + 10523) = 13122 * q + 8429 := by
    rw [Function.iterate_succ_apply', e12, hT]; split_ifs <;> omega
  exact ⟨13, by rw [e13]; omega⟩

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro n hn hr
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with hr | hr
  · exact OMA.E1135o6H2x990213.c2331 (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) (fun v => rfl) n hn hr
  · exact OMA.E1135o6H2x990213.c10523 (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) (fun v => rfl) n hn hr
