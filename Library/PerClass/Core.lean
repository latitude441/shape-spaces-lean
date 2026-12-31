/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Universal.Eng
public import Library.Classes.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

COLUMNS WITH NAMES, AND THE CORE OF A SYSTEM. A core is a family (y in Y) of planar systems without host caps: the further columns ξ y a have names a in a finite type Λ, several of them may lie in ONE unit interval (their order does not depend on y), the caps C y i have constant signs at the named columns, and the caps force the columns to be those of one y (rigidity, stated by names).
(1) The order of the named columns is the same for y and y', so the column number t has the same name for y and y' (two increasing lists with the same range). (2) Between two neighbouring columns there is no integer, so neighbouring cells satisfy `Nb`; with the places 3 or 7 mod 12 the host caps have no neighbouring holes (`sep1`); a hole of C has y <= 2 N1 - 2 and z < M1, a hole of a host cap has y > 2 N1 or z > M1. (3) Rigidity: the point list a on the column numbers gives points by names; a rim cell of a cap is a valid cell; each row has a valid cell off the rim.

Notes on the statements. For all cores.

=== STATEMENTS
* Names, Core : A core (`Core`) is a family of planar systems, one for each point y of a set Y, with further columns that have names; several of them can lie in one unit interval, and their order does not depend on y. Its caps have the same signs at the named columns for all y, different caps are two rows apart, different y have different columns, and the conditions of the caps force the columns to be those of one y.
* col_tau : The column number t has the same name for all y
* next : There is no integer between two neighbouring columns
-/

/-! # Per class: core

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.Per

export PT4.Arith (Good)

end PT4.Per

open Module PT4.Red PT4.Arith PT4.Cls

namespace PT4.Per

section names

variable {Λ : Type}

/-- the column with the name τ: an integer or a further column -/
def cv (ξ : Λ → ℝ) : ℕ ⊕ Λ → ℝ := Sum.elim (fun m => (m : ℝ)) ξ

/-- the names of the columns of the host -/
def In (N1 : ℕ) : ℕ ⊕ Λ → Prop := Sum.elim (fun m => m ≤ N1 + 100) (fun _ => True)

noncomputable def XF [Fintype Λ] (ξ : Λ → ℝ) : Finset ℝ := by classical exact Finset.univ.image ξ

theorem mem_XF [Fintype Λ] {ξ : Λ → ℝ} {x : ℝ} : x ∈ XF ξ ↔ ∃ a, x = ξ a := by
  classical
  simp only [XF, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨a, h⟩ => ⟨a, h.symm⟩, fun ⟨a, h⟩ => ⟨a, h.symm⟩⟩

theorem mem_cols [Fintype Λ] {ξ : Λ → ℝ} {N1 : ℕ} {x : ℝ} : x ∈ Cols (N1 + 100) (XF ξ) ↔ ∃ τ, In N1 τ ∧ x = cv ξ τ := by
  constructor
  · rintro (h | ⟨m, h, rfl⟩)
    · obtain ⟨a, rfl⟩ := mem_XF.1 h; exact ⟨.inr a, trivial, rfl⟩
    · exact ⟨.inl m, h, rfl⟩
  · rintro ⟨m | a, h, rfl⟩
    · exact Or.inr ⟨m, h, rfl⟩
    · exact Or.inl (mem_XF.2 ⟨a, rfl⟩)

/-- neighbouring columns -/
def Nxt (N1 : ℕ) (ξ : Λ → ℝ) (s t : ℕ ⊕ Λ) : Prop := In N1 s ∧ In N1 t ∧ cv ξ s < cv ξ t ∧ ∀ r, In N1 r → ¬ (cv ξ s < cv ξ r ∧ cv ξ r < cv ξ t)

/-- the points B are in convex position in the order of the columns: the line of two neighbours has all other points on one side -/
def Cvx (N1 : ℕ) (ξ : Λ → ℝ) (B : ℕ ⊕ Λ → ℝ × ℝ) : Prop := ∀ s t, Nxt N1 ξ s t → ∃ u v w : ℝ, u + v * (B s).1 + w * (B s).2 = 0 ∧ u + v * (B t).1 + w * (B t).2 = 0 ∧
  ∀ r, In N1 r → r ≠ s → r ≠ t → 0 < u + v * (B r).1 + w * (B r).2

/-- the points B satisfy the conditions of the cap w: a form f + g is zero at the rim cells and is not constant 0 in a row -/
def CapOK (M1 : ℕ) (w : Ell) (ξ : Λ → ℝ) (B : ℕ ⊕ Λ → ℝ × ℝ) : Prop := ∃ f g : Fin 3 → ℝ, (∀ τ, ∀ z : ℕ, w.F (cv ξ τ) z = 0 → PT4.Arith.aff f (B τ) + PT4.Arith.aff g (pt (z : ℝ)) = 0) ∧
  ∀ z : ℕ, z ≤ M1 → ∃ p0, PT4.Arith.aff f p0 + PT4.Arith.aff g (pt (z : ℝ)) ≠ 0

/-- names of further columns with places; the order does not depend on y -/
structure Names {Y : Type} (N1 : ℕ) (pl : Λ → ℕ) (ξ : Y → Λ → ℝ) : Prop where
  pl4 : ∀ a, 4 ≤ pl a ∧ pl a < N1
  od : ∀ a, pl a % 12 = 3 ∨ pl a % 12 = 7
  bd : ∀ y a, (pl a : ℝ) < ξ y a ∧ ξ y a < pl a + 1
  ord : ∀ y y' a b, ξ y a < ξ y b → ξ y' a < ξ y' b
  inx : ∀ y a b, ξ y a = ξ y b → a = b

structure Core {Y ι : Type} [Fintype Λ] (N1 M1 : ℕ) (pl : Λ → ℕ) (ξ : Y → Λ → ℝ) (C : Y → ι → Ell) : Prop where
  nm : Names N1 pl ξ
  sys : ∀ y, Sys0 N1 M1 (XF (ξ y)) (C y)
  same : ∀ y y' i τ, ∀ z : ℕ, ((C y i).F (cv (ξ y) τ) z < 0 ↔ (C y' i).F (cv (ξ y') τ) z < 0) ∧ ((C y i).F (cv (ξ y) τ) z = 0 ↔ (C y' i).F (cv (ξ y') τ) z = 0)
  box : ∀ y i τ, ∀ z : ℕ, (C y i).F (cv (ξ y) τ) z < 0 → 0 < cv (ξ y) τ ∧ cv (ξ y) τ ≤ N1 - 1 ∧ 1 ≤ z ∧ z + 1 ≤ M1
  sep : ∀ y i j τ τ', ∀ z z' : ℕ, (C y i).F (cv (ξ y) τ) z < 0 → (C y j).F (cv (ξ y) τ') z' < 0 → z ≤ z' + 1 → z' ≤ z + 1 → i = j
  inj : ∀ y y', (∀ a, ξ y a = ξ y' a) → y = y'
  rigid : ∀ (y : Y) (B : ℕ ⊕ Λ → ℝ × ℝ), (∀ m : ℕ, m ≤ N1 + 100 → B (.inl m) = pt (m : ℝ)) → Cvx N1 (ξ y) B → (∀ i, CapOK M1 (C y i) (ξ y) B) → ∃ y', ∀ a, B (.inr a) = pt (ξ y' a)

section

variable {Y : Type} {N1 : ℕ} {pl : Λ → ℕ} {ξ : Y → Λ → ℝ}

theorem Names.xi_eq (h : Names N1 pl ξ) (y : Y) (a : Λ) : xi (ξ y a) = 2 * (pl a : ℤ) + 1 := by
  obtain ⟨h1, h2⟩ := h.bd y a
  have a1 := (gt_iff_xi (ξ y a) (pl a)).1 (by push_cast; exact h1)
  have a2 := (lt_iff_xi (ξ y a) (pl a + 1)).1 (by push_cast; exact h2)
  omega

theorem Names.xi_same (h : Names N1 pl ξ) (y y' : Y) (τ : ℕ ⊕ Λ) : xi (cv (ξ y) τ) = xi (cv (ξ y') τ) := by
  rcases τ with m | a
  · rfl
  · show xi (ξ y a) = xi (ξ y' a); rw [h.xi_eq, h.xi_eq]

theorem Names.ordt (h : Names N1 pl ξ) (y y' : Y) (s t : ℕ ⊕ Λ) (k : cv (ξ y) s < cv (ξ y) t) : cv (ξ y') s < cv (ξ y') t := by
  rcases s with m | a <;> rcases t with m' | b
  · exact k
  · have k1 : ((m : ℤ) : ℝ) < ξ y b := by push_cast; exact k
    have := (gt_iff_xi (ξ y' b) m).2 (by rw [h.xi_eq, ← h.xi_eq y]; exact (gt_iff_xi _ _).1 k1)
    push_cast at this; exact this
  · have k1 : ξ y a < ((m' : ℤ) : ℝ) := by push_cast; exact k
    have := (lt_iff_xi (ξ y' a) m').2 (by rw [h.xi_eq, ← h.xi_eq y]; exact (lt_iff_xi _ _).1 k1)
    push_cast at this; exact this
  · exact h.ord y y' a b k

theorem Names.ordt_iff (h : Names N1 pl ξ) (y y' : Y) (s t : ℕ ⊕ Λ) : cv (ξ y) s < cv (ξ y) t ↔ cv (ξ y') s < cv (ξ y') t := ⟨h.ordt y y' s t, h.ordt y' y s t⟩

theorem Names.cv_inj (h : Names N1 pl ξ) (y : Y) {s t : ℕ ⊕ Λ} (e : cv (ξ y) s = cv (ξ y) t) : s = t := by
  have ne : ∀ (m : ℕ) a, (m : ℝ) ≠ ξ y a := by
    intro m a e
    have := h.xi_eq y a
    rw [← e] at this
    have q := xi_int (m : ℤ)
    push_cast at q
    omega
  rcases s with m | a <;> rcases t with m' | b
  · exact congrArg _ (Nat.cast_injective e)
  · exact absurd e (ne _ _)
  · exact absurd e.symm (ne _ _)
  · exact congrArg _ (h.inx y a b e)

theorem Names.eqt_iff (h : Names N1 pl ξ) (y y' : Y) (s t : ℕ ⊕ Λ) : cv (ξ y) s = cv (ξ y) t ↔ cv (ξ y') s = cv (ξ y') t :=
  ⟨fun e => by rw [h.cv_inj y e], fun e => by rw [h.cv_inj y' e]⟩

variable [Fintype Λ]

theorem Names.good (h : Names N1 pl ξ) (y : Y) : Good N1 (XF (ξ y)) := by
  intro x hx
  obtain ⟨a, rfl⟩ := mem_XF.1 hx
  obtain ⟨h1, h2⟩ := h.bd y a
  have h3 : (4 : ℝ) ≤ pl a := by exact_mod_cast (h.pl4 a).1
  have h4 : (pl a : ℝ) + 1 ≤ N1 := by exact_mod_cast (h.pl4 a).2
  refine ⟨by linarith, by linarith, fun k e => ?_⟩
  have := h.xi_eq y a
  rw [e, xi_int] at this
  omega

theorem Names.card (h : Names N1 pl ξ) (y : Y) : (XF (ξ y)).card = Fintype.card Λ := by
  classical
  rw [show XF (ξ y) = Finset.univ.image (ξ y) by unfold XF; congr]
  exact Finset.card_image_of_injective _ (h.inx y)

theorem Names.nn_eq (h : Names N1 pl ξ) (y : Y) : nn N1 (XF (ξ y)) = N1 + Fintype.card Λ + 100 + 1 := by simp only [nn, h.card y]

theorem Names.col_name (h : Names N1 pl ξ) (y : Y) {t : ℕ} (ht : t < N1 + Fintype.card Λ + 100 + 1) : ∃ τ, In N1 τ ∧ col N1 (XF (ξ y)) t = cv (ξ y) τ :=
  mem_cols.1 (col_mem (h.good y) (by rw [h.nn_eq]; exact ht))

theorem Names.col_of (h : Names N1 pl ξ) (y : Y) {τ : ℕ ⊕ Λ} (hτ : In N1 τ) : ∃ t, t < N1 + Fintype.card Λ + 100 + 1 ∧ col N1 (XF (ξ y)) t = cv (ξ y) τ := by
  obtain ⟨t, h1, h2⟩ := col_surj (h.good y) (mem_cols.2 ⟨τ, hτ, rfl⟩)
  rw [h.nn_eq] at h1; exact ⟨t, h1, h2⟩

/-- the column number t has the same name for all y -/
theorem Names.col_tau (h : Names N1 pl ξ) (y y' : Y) {t : ℕ} (ht : t < N1 + Fintype.card Λ + 100 + 1) : ∃ τ, In N1 τ ∧ col N1 (XF (ξ y)) t = cv (ξ y) τ ∧ col N1 (XF (ξ y')) t = cv (ξ y') τ := by
  have ex : ∀ i : Fin (N1 + Fintype.card Λ + 100 + 1), ∃ τ, In N1 τ ∧ col N1 (XF (ξ y)) i = cv (ξ y) τ := fun i => h.col_name y i.2
  choose τ hτ using ex
  have m1 : StrictMono fun i : Fin (N1 + Fintype.card Λ + 100 + 1) => cv (ξ y') (τ i) := by
    intro i j k
    apply h.ordt y y'
    rw [← (hτ i).2, ← (hτ j).2]
    exact col_mono (h.good y) k (by rw [h.nn_eq]; exact j.2)
  have m2 : StrictMono fun i : Fin (N1 + Fintype.card Λ + 100 + 1) => col N1 (XF (ξ y')) i := fun i j k => col_mono (h.good y') k (by rw [h.nn_eq]; exact j.2)
  have r : Set.range (fun i : Fin (N1 + Fintype.card Λ + 100 + 1) => cv (ξ y') (τ i)) = Set.range fun i : Fin (N1 + Fintype.card Λ + 100 + 1) => col N1 (XF (ξ y')) i := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨t, h1, h2⟩ := h.col_of y' (hτ i).1
      exact ⟨⟨t, h1⟩, h2⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨σ, h1, h2⟩ := h.col_name y' i.2
      obtain ⟨t, h3, h4⟩ := h.col_of y h1
      refine ⟨⟨t, h3⟩, ?_⟩
      have : τ ⟨t, h3⟩ = σ := h.cv_inj y (by rw [← (hτ ⟨t, h3⟩).2]; exact h4)
      show cv (ξ y') (τ ⟨t, h3⟩) = col N1 (XF (ξ y')) i
      rw [this, h2]
  have e := congrFun ((StrictMono.range_inj_of_wellFoundedLT m1 m2).1 r) ⟨t, ht⟩
  exact ⟨τ ⟨t, ht⟩, (hτ ⟨t, ht⟩).1, (hτ ⟨t, ht⟩).2, e.symm⟩

theorem Names.od_xi (h : Names N1 pl ξ) (y : Y) (τ : ℕ ⊕ Λ) : Od (xi (cv (ξ y) τ)) := by
  unfold Od
  rcases τ with m | a
  · left
    have q := xi_int (m : ℤ)
    push_cast at q
    show xi (m : ℝ) % 2 = 0
    omega
  · have := h.od a
    show xi (ξ y a) % 2 = 0 ∨ xi (ξ y a) % 24 = 7 ∨ xi (ξ y a) % 24 = 15
    rw [h.xi_eq]; omega

theorem cv_nonneg {y : Y} (h : Names N1 pl ξ) (τ : ℕ ⊕ Λ) : 0 ≤ cv (ξ y) τ := by
  rcases τ with m | a
  · exact Nat.cast_nonneg m
  · have := (h.bd y a).1
    have h3 : (0 : ℝ) ≤ pl a := Nat.cast_nonneg _
    show 0 ≤ ξ y a
    linarith

theorem cv_le {y : Y} (h : Names N1 pl ξ) {τ : ℕ ⊕ Λ} (k : In N1 τ) : cv (ξ y) τ ≤ N1 + 100 := by
  rcases τ with m | a
  · show (m : ℝ) ≤ _; exact_mod_cast k
  · have := (h.bd y a).2
    have h4 : (pl a : ℝ) + 1 ≤ N1 := by exact_mod_cast (h.pl4 a).2
    show ξ y a ≤ _
    linarith

/-- there is no integer between two neighbouring columns -/
theorem Names.next (h : Names N1 pl ξ) (y : Y) {t : ℕ} (ht : t + 1 < N1 + Fintype.card Λ + 100 + 1) :
    xi (col N1 (XF (ξ y)) t) ≤ xi (col N1 (XF (ξ y)) (t + 1)) ∧ xi (col N1 (XF (ξ y)) (t + 1)) ≤ 2 * (xi (col N1 (XF (ξ y)) t) / 2) + 2 := by
  have hg := h.good y
  have n := h.nn_eq y
  have lt := col_mono hg (show t < t + 1 by omega) (by rw [n]; exact ht)
  obtain ⟨τ, i1, e1⟩ := h.col_name y (t := t) (by omega)
  obtain ⟨τ', i2, e2⟩ := h.col_name y ht
  have p0 := cv_nonneg (y := y) h τ
  have p1 := cv_le (y := y) h i2
  rw [← e1] at p0; rw [← e2] at p1
  constructor
  · by_contra k
    rcases Int.emod_two_eq_zero_or_one (xi (col N1 (XF (ξ y)) t)) with q | q
    · have a := (lt_iff_xi (col N1 (XF (ξ y)) (t + 1)) (xi (col N1 (XF (ξ y)) t) / 2)).2 (by omega)
      have b := (ge_iff_xi (col N1 (XF (ξ y)) t) (xi (col N1 (XF (ξ y)) t) / 2)).2 (by omega)
      linarith
    · have a := (le_iff_xi (col N1 (XF (ξ y)) (t + 1)) (xi (col N1 (XF (ξ y)) t) / 2)).2 (by omega)
      have b := (gt_iff_xi (col N1 (XF (ξ y)) t) (xi (col N1 (XF (ξ y)) t) / 2)).2 (by omega)
      linarith
  · by_contra k
    have a := (lt_iff_xi (col N1 (XF (ξ y)) t) (xi (col N1 (XF (ξ y)) t) / 2 + 1)).2 (by omega)
    have b := (gt_iff_xi (col N1 (XF (ξ y)) (t + 1)) (xi (col N1 (XF (ξ y)) t) / 2 + 1)).2 (by omega)
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = xi (col N1 (XF (ξ y)) t) / 2 + 1 := by
      refine ⟨(xi (col N1 (XF (ξ y)) t) / 2 + 1).toNat, Int.toNat_of_nonneg ?_⟩
      have : (0 : ℝ) < ((xi (col N1 (XF (ξ y)) t) / 2 + 1 : ℤ) : ℝ) := by linarith
      exact (by exact_mod_cast this : (0 : ℤ) < _).le
    rw [← hm] at a b
    have mb : m ≤ N1 + 100 := by
      have : (m : ℝ) < ((N1 + 100 : ℕ) : ℝ) := by push_cast at b ⊢; linarith
      exact (by exact_mod_cast this : m < N1 + 100).le
    obtain ⟨s, s1, s2⟩ := h.col_of y (τ := .inl m) mb
    have s2' : col N1 (XF (ξ y)) s = ((m : ℤ) : ℝ) := by rw [s2]; simp [cv]
    rw [← s2'] at a b
    have c1 := (col_lt_iff hg (by rw [n]; omega) (by rw [n]; exact s1)).1 a
    have c2 := (col_lt_iff hg (by rw [n]; exact s1) (by rw [n]; exact ht)).1 b
    omega

theorem Names.first (h : Names N1 pl ξ) (y : Y) : col N1 (XF (ξ y)) 0 = 0 := by
  obtain ⟨s, s1, s2⟩ := h.col_of y (τ := .inl 0) (Nat.zero_le _)
  have s3 : col N1 (XF (ξ y)) s = 0 := by rw [s2]; simp [cv]
  rcases Nat.eq_zero_or_pos s with e | e
  · rw [e] at s3; exact s3
  · have := col_mono (h.good y) e (by rw [h.nn_eq]; exact s1)
    obtain ⟨τ, -, e1⟩ := h.col_name y (t := 0) (by omega)
    have p := cv_nonneg (y := y) h τ
    rw [← e1] at p; linarith

end

section

variable {Y ι : Type} [Fintype Λ] {N1 M1 : ℕ} {pl : Λ → ℕ} {ξ : Y → Λ → ℝ} {C : Y → ι → Ell}

theorem Core.grid (h : Core N1 M1 pl ξ C) (y : Y) : Grid (N1 + Fintype.card Λ + 100 + 1) (mm M1) (col N1 (XF (ξ y))) (fun k => (k : ℝ)) (EE N1 M1 (Fintype.card Λ) (XF (ξ y)) (C y)) := by
  have hc := h.nm.card y
  have hg := h.nm.good y
  have n := h.nm.nn_eq y
  have hA := h.sys y
  have name := fun {t : ℕ} (ht : t < N1 + Fintype.card Λ + 100 + 1) => h.nm.col_name y ht
  have nex := fun {t : ℕ} (ht : t + 1 < N1 + Fintype.card Λ + 100 + 1) => h.nm.next y ht
  have f0 := h.nm.first y
  have odx : ∀ {t : ℕ}, t < N1 + Fintype.card Λ + 100 + 1 → Od (xi (col N1 (XF (ξ y)) t)) := by
    intro t ht; obtain ⟨τ, -, e⟩ := name ht; rw [e]; exact h.nm.od_xi y τ
  -- holes of the system
  have bx : ∀ i {t r : ℕ}, t < N1 + Fintype.card Λ + 100 + 1 → (C y i).F (col N1 (XF (ξ y)) t) r < 0 → 1 ≤ xi (col N1 (XF (ξ y)) t) ∧ xi (col N1 (XF (ξ y)) t) + 2 ≤ 2 * N1 ∧ 1 ≤ r ∧ r + 1 ≤ M1 := by
    intro i t r ht hh
    obtain ⟨τ, -, e⟩ := name ht
    rw [e] at hh ⊢
    obtain ⟨b1, b2, b3, b4⟩ := h.box y i τ r hh
    have c1 := (gt_iff_xi (cv (ξ y) τ) 0).1 (by push_cast; exact b1)
    have c2 := (le_iff_xi (cv (ξ y) τ) (N1 - 1)).1 (by push_cast; exact b2)
    omega
  have inn : ∀ (κ : Kap ι N1 M1 (XF (ξ y))) {t r : ℕ}, t < nn N1 (XF (ξ y)) → (EE N1 M1 (XF (ξ y)).card (XF (ξ y)) (C y) κ).F (col N1 (XF (ξ y)) t) r < 0 → 1 ≤ t ∧ t + 1 < nn N1 (XF (ξ y)) ∧ 1 ≤ r ∧ r + 1 < mm M1 := by
    intro κ t r ht hh
    have ce := cell hg ht
    have f1 : t = 0 → xi (col N1 (XF (ξ y)) t) = 0 := fun e => by rw [e, f0]; have := xi_int 0; push_cast at this; exact this
    have ht' := ht
    rw [n] at ht'
    simp only [nn, mm] at ht ⊢
    rcases κ with i | d
    · have b := bx i ht' hh
      unfold Cl at ce
      have : t ≠ 0 := fun e => by have := f1 e; omega
      omega
    · have b := bord ce (fun e => by rw [f1 (by omega)]) ((c0_signs hg d.2 (by simpa only [nn] using ht) r).1 hh) d.2
      omega
  revert hc n name nex odx bx
  generalize Fintype.card Λ = c
  intro hc n name nex odx bx
  subst hc
  refine { hn := by omega, hm := by simp only [mm]; omega, hf := fun a b k k' => col_mono hg k k', hg := fun a b k _ => Nat.cast_lt.2 k, pos := fun κ => by rw [EE_cap]; exact cap_pos hA κ, nb0 := ?_, nb := ?_, bdA := ?_, bdB := ?_ }
  · intro κ κ' ne t r ht hr hh
    by_contra k
    rw [EE_cap] at hh k
    exact ne (disj hA κ κ' ht r hh (not_lt.1 k))
  · intro κ κ' ne t t' r r' ht ht' hr hr' a1 a2 b1 b2 e hh
    by_contra k
    rw [not_le] at k
    apply ne
    have nbr : Nb t (xi (col N1 (XF (ξ y)) t)) r t' (xi (col N1 (XF (ξ y)) t')) r' := by
      unfold Nb
      by_cases tt : t = t'
      · left; rw [tt]; omega
      · have e' : r = r' := e.resolve_left tt
        rcases Nat.lt_or_ge t t' with q | q
        · right; left
          have s : t' = t + 1 := by omega
          subst s
          have := nex ht'
          omega
        · right; right
          have s : t = t' + 1 := by omega
          subst s
          have := nex ht
          omega
    have ce := cell hg ht
    have ce' := cell hg ht'
    have od := odx ht
    have od' := odx ht'
    rcases κ with i | d <;> rcases κ' with j | d'
    · obtain ⟨τ, -, e1⟩ := name ht
      obtain ⟨τ', -, e2⟩ := name ht'
      have hh1 : (C y i).F (col N1 (XF (ξ y)) t) r < 0 := hh
      have k1 : (C y j).F (col N1 (XF (ξ y)) t') r' < 0 := k
      rw [e1] at hh1; rw [e2] at k1
      exact congrArg Sum.inl (h.sep y i j τ τ' r r' hh1 k1 b1 b2)
    · exfalso
      have b := bx i ht hh
      have o := hol_out ce' ((c0_signs hg d'.2 ht' r').1 k)
      unfold Nb at nbr; omega
    · exfalso
      have b := bx j ht' k
      have o := hol_out ce ((c0_signs hg d.2 ht r).1 hh)
      unfold Nb at nbr; omega
    · exact congrArg Sum.inr (Subtype.ext (sep1 ce ce' od od' nbr ((c0_signs hg d.2 ht r).1 hh) (rf_of hh) ((c0_signs hg d'.2 ht' r').1 k) (rf_of k)))
  · intro κ r hr
    refine ⟨not_lt.1 fun k => ?_, not_lt.1 fun k => ?_⟩
    · have := inn κ (t := 0) (by simp only [nn]; omega) k; omega
    · have := inn κ (t := N1 + (XF (ξ y)).card + 100 + 1 - 1) (by simp only [nn]; omega) k; simp only [nn] at this; omega
  · intro κ t ht
    refine ⟨not_lt.1 fun k => ?_, not_lt.1 fun k => ?_⟩
    · have := inn κ (r := 0) ht k; omega
    · have := inn κ (r := mm M1 - 1) ht k; omega

theorem Core.same' (h : Core N1 M1 pl ξ C) (y y' : Y) : Same (N1 + Fintype.card Λ + 100 + 1) (mm M1) (col N1 (XF (ξ y))) (fun k => (k : ℝ)) (col N1 (XF (ξ y'))) (fun k => (k : ℝ))
    (EE N1 M1 (Fintype.card Λ) (XF (ξ y)) (C y)) (EE N1 M1 (Fintype.card Λ) (XF (ξ y')) (C y')) := by
  intro κ t r ht hr
  obtain ⟨τ, -, e, e'⟩ := h.nm.col_tau y y' ht
  rcases κ with i | d
  · show ((C y i).F (col N1 (XF (ξ y)) t) r < 0 ↔ (C y' i).F (col N1 (XF (ξ y')) t) r < 0) ∧ ((C y i).F (col N1 (XF (ξ y)) t) r = 0 ↔ (C y' i).F (col N1 (XF (ξ y')) t) r = 0)
    rw [e, e']; exact h.same y y' i τ r
  · exact c0_same (h.nm.good y) (h.nm.good y') (by rw [h.nm.card, h.nm.card]) (by rw [h.nm.nn_eq]; exact ht) (by rw [e, e']; exact h.nm.xi_same y y' τ) (by rw [h.nm.card]; exact d.2) r

end

end names

end PT4.Per
