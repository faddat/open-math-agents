import OMAReductions.R_oeis_a254041_R1
import Mathlib

-- Step oeis-a254041.R1.H1: for 4 < n <= 300, an explicit sexy prime p with 2n - p a sexy prime.

namespace A254o8

def go (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, f+1 => if n < d*d then true else if n % d = 0 then false else go n (d+1) f

lemma go_spec (n : ℕ) : ∀ f d, 1 ≤ d → n < (d+f)*(d+f) →
    (go n d f = true ↔ ∀ m, d ≤ m → m*m ≤ n → ¬ m ∣ n) := by
  intro f
  induction f with
  | zero =>
    intro d hd h
    simp only [Nat.add_zero] at h
    simp only [go, true_iff]
    intro m hm hmm
    have : d*d ≤ m*m := Nat.mul_le_mul hm hm
    omega
  | succ f ih =>
    intro d hd h
    simp only [go]
    by_cases h1 : n < d*d
    · simp only [h1, if_true, true_iff]
      intro m hm hmm
      have : d*d ≤ m*m := Nat.mul_le_mul hm hm
      omega
    · simp only [h1, if_false]
      by_cases h2 : n % d = 0
      · simp only [h2, if_true]
        simp only [Bool.false_eq_true, false_iff, not_forall, not_not]
        exact ⟨d, le_rfl, by omega, Nat.dvd_of_mod_eq_zero h2⟩
      · simp only [h2, if_false]
        rw [ih (d+1) (by omega) (by rw [show d+1+f = d+(f+1) by omega]; exact h)]
        constructor
        · intro H m hm hmm
          rcases Nat.eq_or_lt_of_le hm with e | e
          · subst e; intro hd'; exact h2 (Nat.mod_eq_zero_of_dvd hd')
          · exact H m e hmm
        · intro H m hm hmm
          exact H m (by omega) hmm

def ptest (n : ℕ) : Bool := 2 ≤ n && go n 2 n

lemma ptest_iff (n : ℕ) : ptest n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt, ptest, Bool.and_eq_true, decide_eq_true_iff,
    go_spec n n 2 (by norm_num) (by nlinarith)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mp hs)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mpr hs)⟩


def sx (p : ℕ) : Bool := ptest p && (ptest (p - 6) || ptest (p + 6))

lemma sx_iff (p : ℕ) : sx p = true → OMA.S_oeis_a254041.IsA136207 p := by
  intro h
  simp only [sx, Bool.and_eq_true, Bool.or_eq_true] at h
  exact ⟨(ptest_iff _).1 h.1, h.2.imp (ptest_iff _).1 (ptest_iff _).1⟩

def tab : List (ℕ × ℕ) := [(5, 5), (6, 5), (7, 7), (8, 5), (9, 5), (10, 7), (11, 5), (12, 5), (13, 7), (14, 5), (15, 7), (16, 13), (17, 5), (18, 5), (19, 7), (20, 11), (21, 5), (22, 7), (23, 5), (24, 5), (25, 7), (26, 5), (27, 7), (28, 13), (29, 5), (30, 7), (31, 19), (32, 5), (33, 5), (34, 7), (35, 11), (36, 5), (37, 7), (38, 17), (39, 5), (40, 7), (41, 23), (42, 5), (43, 7), (44, 5), (45, 7), (46, 13), (47, 5), (48, 7), (49, 19), (50, 11), (51, 5), (52, 7), (53, 5), (54, 5), (55, 7), (56, 5), (57, 5), (58, 7), (59, 5), (60, 7), (61, 13), (62, 11), (63, 13), (64, 19), (65, 17), (66, 19), (67, 31), (68, 5), (69, 7), (70, 31), (71, 5), (72, 7), (73, 37), (74, 11), (75, 13), (76, 43), (77, 17), (78, 5), (79, 7), (80, 23), (81, 5), (82, 7), (83, 29), (84, 5), (85, 7), (86, 5), (87, 7), (88, 13), (89, 5), (90, 7), (91, 19), (92, 5), (93, 7), (94, 31), (95, 11), (96, 13), (97, 31), (98, 5), (99, 5), (100, 7), (101, 5), (102, 5), (103, 7), (104, 11), (105, 11), (106, 13), (107, 17), (108, 17), (109, 19), (110, 23), (111, 23), (112, 31), (113, 29), (114, 5), (115, 7), (116, 5), (117, 5), (118, 7), (119, 5), (120, 7), (121, 13), (122, 5), (123, 7), (124, 19), (125, 11), (126, 13), (127, 31), (128, 5), (129, 7), (130, 31), (131, 5), (132, 7), (133, 37), (134, 5), (135, 7), (136, 43), (137, 5), (138, 5), (139, 7), (140, 11), (141, 5), (142, 7), (143, 17), (144, 5), (145, 7), (146, 23), (147, 11), (148, 13), (149, 29), (150, 17), (151, 19), (152, 41), (153, 23), (154, 31), (155, 41), (156, 5), (157, 7), (158, 5), (159, 5), (160, 7), (161, 5), (162, 7), (163, 13), (164, 11), (165, 13), (166, 19), (167, 17), (168, 5), (169, 7), (170, 23), (171, 5), (172, 7), (173, 29), (174, 11), (175, 13), (176, 5), (177, 7), (178, 19), (179, 5), (180, 7), (181, 31), (182, 5), (183, 7), (184, 31), (185, 11), (186, 5), (187, 7), (188, 17), (189, 5), (190, 7), (191, 23), (192, 5), (193, 7), (194, 5), (195, 7), (196, 13), (197, 5), (198, 7), (199, 19), (200, 11), (201, 13), (202, 31), (203, 17), (204, 19), (205, 31), (206, 23), (207, 31), (208, 37), (209, 29), (210, 31), (211, 43), (212, 41), (213, 37), (214, 61), (215, 41), (216, 43), (217, 61), (218, 47), (219, 5), (220, 7), (221, 53), (222, 5), (223, 7), (224, 5), (225, 7), (226, 13), (227, 5), (228, 7), (229, 19), (230, 11), (231, 5), (232, 7), (233, 5), (234, 5), (235, 7), (236, 5), (237, 7), (238, 13), (239, 11), (240, 13), (241, 19), (242, 17), (243, 19), (244, 31), (245, 23), (246, 29), (247, 31), (248, 29), (249, 31), (250, 37), (251, 41), (252, 37), (253, 43), (254, 5), (255, 7), (256, 73), (257, 5), (258, 7), (259, 61), (260, 11), (261, 13), (262, 61), (263, 17), (264, 19), (265, 67), (266, 23), (267, 31), (268, 73), (269, 29), (270, 31), (271, 79), (272, 41), (273, 5), (274, 7), (275, 41), (276, 5), (277, 7), (278, 47), (279, 11), (280, 13), (281, 5), (282, 7), (283, 19), (284, 5), (285, 7), (286, 31), (287, 5), (288, 5), (289, 7), (290, 11), (291, 5), (292, 7), (293, 17), (294, 11), (295, 13), (296, 5), (297, 7), (298, 19), (299, 5), (300, 7)]

set_option maxRecDepth 100000 in
lemma cover : ∀ n < 301, 4 < n → tab.any (fun e => e.1 == n && decide (e.2 ≤ 2 * e.1) &&
    sx e.2 && sx (2 * e.1 - e.2)) = true := by
  decide +kernel

end A254o8

theorem OMA.solution : OMA.R_oeis_a254041_R1.H1 := by
  intro n hn h4
  have hc := A254o8.cover n (by omega) h4
  rw [List.any_eq_true] at hc
  obtain ⟨e, -, he⟩ := hc
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he
  obtain ⟨⟨⟨rfl, hle⟩, h1⟩, h2⟩ := he
  exact ⟨e.2, 2 * e.1 - e.2, A254o8.sx_iff _ h1, A254o8.sx_iff _ h2, by omega⟩
