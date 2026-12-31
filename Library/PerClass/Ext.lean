/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.PerClass.Core

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
THE EXTENSION OF A CORE. New columns with names in Λ' are put at places past the old columns, and m new chord caps in new rows past the old rows; if the chord relations force the points of the new columns from the points of the old columns, then the extended data are a core again, with the same set Y of points.
The chord cap number j has the rows T-1, T, T+1 with T = M1 + 2 + 4j; its holes lie in these rows, all old holes in the rows < M1, and the rows of two new caps are two apart. An old cap is > 0 at x >= N1 and at z >= M1 (I1), so it has no hole at a new column. The signs of a chord cap at the columns are order relations between columns, so they do not depend on y. Rigidity: neighbours of the old system are neighbours of the new system (new columns are at places >= N1 + 100), so the old rigidity gives a point y'; the relation of each new cap (two rim cells in the row T, two in the row T+1) gives the new columns by the hypothesis `solve`.

Notes on the statements. For all cores, all finite Λ' and all m. No hypothesis on fields.

=== STATEMENTS
* Ext, chord_sign, ext : Let a core be given, with new columns at places >= N1 + 100 and m new chord caps in new rows. If the relations of the new caps force the points of the new columns from those of the old columns (`Ext`), then the old and the new data together are a core with the same set Y (`Core.ext`).
* new_col : a column of the new system is an old one or >= N1
-/

/-! # Per class: ext

An extract: this file holds only a part of the declarations of a larger file. -/

open Module PT4.Red PT4.Arith PT4.Cls

namespace PT4.Per

section

variable {Λ Λ' Y ι : Type}

/-- the old and the new columns -/
def exi (ξ : Y → Λ → ℝ) (ξ' : Y → Λ' → ℝ) (y : Y) : Λ ⊕ Λ' → ℝ := Sum.elim (ξ y) (ξ' y)

/-- an old name as a name of the new system -/
def up : ℕ ⊕ Λ → ℕ ⊕ (Λ ⊕ Λ') := Sum.map id Sum.inl

/-- the centre row of the new cap number j -/
def Tr (M1 j : ℕ) : ℕ := M1 + 2 + 4 * j

/-- the caps -/
noncomputable def exC {m : ℕ} (M1 : ℕ) (ξ : Y → Λ → ℝ) (ξ' : Y → Λ' → ℝ) (C : Y → ι → Ell) (q : Fin m → Fin 4 → ℕ ⊕ (Λ ⊕ Λ')) (y : Y) : ι ⊕ Fin m → Ell :=
  Sum.elim (C y) fun j => chord (cv (exi ξ ξ' y) (q j 0)) (cv (exi ξ ξ' y) (q j 1)) (cv (exi ξ ξ' y) (q j 2)) (Tr M1 j)

/-- the data of an extension -/
structure Ext {m : ℕ} (N1 N1' : ℕ) (pl : Λ → ℕ) (pl' : Λ' → ℕ) (ξ : Y → Λ → ℝ) (ξ' : Y → Λ' → ℝ) (q : Fin m → Fin 4 → ℕ ⊕ (Λ ⊕ Λ')) : Prop where
  hN : N1 + 101 ≤ N1'
  far : ∀ b, N1 + 100 ≤ pl' b
  nm : Names N1' (Sum.elim pl pl') (exi ξ ξ')
  ch : ∀ y j, Ch (cv (exi ξ ξ' y) (q j 0)) (cv (exi ξ ξ' y) (q j 1)) (cv (exi ξ ξ' y) (q j 2)) (cv (exi ξ ξ' y) (q j 3))
  top : ∀ y j, cv (exi ξ ξ' y) (q j 1) ≤ N1' - 1
  solve : ∀ (y : Y) (B : ℕ ⊕ (Λ ⊕ Λ') → ℝ × ℝ), (∀ k : ℕ, k ≤ N1' + 100 → B (.inl k) = pt (k : ℝ)) → (∀ a, B (.inr (.inl a)) = pt (ξ y a)) →
    (∀ j, ((B (q j 1)).1 - (B (q j 0)).1) * ((B (q j 3)).2 - (B (q j 2)).2) - ((B (q j 1)).2 - (B (q j 0)).2) * ((B (q j 3)).1 - (B (q j 2)).1) = 0) → ∀ b, B (.inr (.inr b)) = pt (ξ' y b)

/-- the signs of a chord cap -/
theorem chord_sign {x1 x2 x3 x4 X : ℝ} (h : Ch x1 x2 x3 x4) (T z : ℕ) :
    ((chord x1 x2 x3 T).F X z < 0 ↔ (z = T ∧ x1 < X ∧ X < x2) ∨ ((z = T + 1 ∨ T = z + 1) ∧ x3 < X ∧ X < x4)) ∧
    ((chord x1 x2 x3 T).F X z = 0 ↔ (z = T ∧ (X = x1 ∨ X = x2)) ∨ ((z = T + 1 ∨ T = z + 1) ∧ (X = x3 ∨ X = x4))) := by
  by_cases e : z = T
  · subst e
    obtain ⟨a, b⟩ := ch0 (T := (z : ℝ)) (X := X) h
    rw [a, b]
    constructor <;> constructor
    · exact fun k => Or.inl ⟨rfl, k⟩
    · rintro (k | ⟨k, -⟩)
      · exact k.2
      · omega
    · exact fun k => Or.inl ⟨rfl, k⟩
    · rintro (k | ⟨k, -⟩)
      · exact k.2
      · omega
  · by_cases e1 : z = T + 1 ∨ T = z + 1
    · have hz : ((z : ℝ) - T) ^ 2 = 1 := by rcases e1 with k | k <;> rw [k] <;> push_cast <;> ring
      obtain ⟨a, b⟩ := ch1 (X := X) h hz
      rw [a, b]
      exact ⟨⟨fun k => Or.inr ⟨e1, k⟩, fun k => k.elim (fun k => absurd k.1 e) (fun k => k.2)⟩, ⟨fun k => Or.inr ⟨e1, k⟩, fun k => k.elim (fun k => absurd k.1 e) (fun k => k.2)⟩⟩
    · have hz : (4 : ℝ) ≤ ((z : ℝ) - T) ^ 2 := by
        rcases Nat.lt_or_ge z T with k | k
        · have : (z : ℝ) + 2 ≤ T := by exact_mod_cast (by omega : z + 2 ≤ T)
          nlinarith
        · have : (T : ℝ) + 2 ≤ z := by exact_mod_cast (by omega : T + 2 ≤ z)
          nlinarith
      have p := ch_far (X := X) h hz
      exact ⟨⟨fun k => absurd k (not_lt.2 p.le), fun k => (k.elim (fun k => absurd k.1 e) (fun k => absurd k.1 e1))⟩,
        ⟨fun k => absurd k p.ne', fun k => (k.elim (fun k => absurd k.1 e) (fun k => absurd k.1 e1))⟩⟩

variable [Fintype Λ] [Fintype Λ'] {m N1 N1' M1 : ℕ} {pl : Λ → ℕ} {pl' : Λ' → ℕ} {ξ : Y → Λ → ℝ} {ξ' : Y → Λ' → ℝ} {C : Y → ι → Ell} {q : Fin m → Fin 4 → ℕ ⊕ (Λ ⊕ Λ')}

theorem cv_up (y : Y) (τ : ℕ ⊕ Λ) : cv (exi ξ ξ' y) (up τ) = cv (ξ y) τ := by rcases τ with m | a <;> rfl

/-- a column of the new system is an old one or >= N1 -/
theorem new_col (h : Ext N1 N1' pl pl' ξ ξ' q) (y : Y) (τ : ℕ ⊕ (Λ ⊕ Λ')) : (∃ σ : ℕ ⊕ Λ, In N1 σ ∧ τ = up σ) ∨ (N1 : ℝ) + 100 < cv (exi ξ ξ' y) τ := by
  rcases τ with k | a | b
  · by_cases e : k ≤ N1 + 100
    · exact Or.inl ⟨.inl k, e, rfl⟩
    · right; show (N1 : ℝ) + 100 < k; exact_mod_cast (by omega : N1 + 100 < k)
  · exact Or.inl ⟨.inr a, trivial, rfl⟩
  · right
    have h1 : (pl' b : ℝ) < ξ' y b := (h.nm.bd y (.inr b)).1
    have h2 : (N1 : ℝ) + 100 ≤ pl' b := by exact_mod_cast h.far b
    show (N1 : ℝ) + 100 < ξ' y b
    linarith

theorem Core.ext (K : Core N1 M1 pl ξ C) (h : Ext N1 N1' pl pl' ξ ξ' q) : Core N1' (M1 + 4 * m + 4) (Sum.elim pl pl') (exi ξ ξ') (exC M1 ξ ξ' C q) := by
  have hNr : (N1 : ℝ) + 101 ≤ N1' := by exact_mod_cast h.hN
  have posOld : ∀ y i τ, (N1 : ℝ) + 100 < cv (exi ξ ξ' y) τ → ∀ z : ℝ, 0 < (C y i).F (cv (exi ξ ξ' y) τ) z := fun y i τ k z => (K.sys y).I1 i _ z (Or.inl (by linarith))
  have good' : ∀ y, Good N1' (XF (exi ξ ξ' y)) := h.nm.good
  have colsub : ∀ y x, x ∈ Cols N1' (XF (exi ξ ξ' y)) → x ∈ Cols N1 (XF (ξ y)) ∨ (N1 : ℝ) ≤ x := by
    rintro y x (hx | ⟨k, h1, rfl⟩)
    · obtain ⟨a, rfl⟩ := mem_XF.1 hx
      rcases a with a | b
      · exact Or.inl (Or.inl (mem_XF.2 ⟨a, rfl⟩))
      · right
        rcases new_col h y (.inr (.inr b)) with ⟨σ, -, e⟩ | e
        · rcases σ with k | a <;> simp [up] at e
        · have e' : (N1 : ℝ) + 100 < ξ' y b := e
          show (N1 : ℝ) ≤ ξ' y b
          linarith
    · by_cases e : k ≤ N1
      · exact Or.inl (Or.inr ⟨k, e, rfl⟩)
      · right; exact_mod_cast (by omega : N1 ≤ k)
  have subcol : ∀ y x, x ∈ Cols N1 (XF (ξ y)) → x ∈ Cols N1' (XF (exi ξ ξ' y)) := by
    rintro y x (hx | ⟨k, h1, rfl⟩)
    · obtain ⟨a, rfl⟩ := mem_XF.1 hx
      exact Or.inl (mem_XF.2 ⟨.inl a, rfl⟩)
    · exact Or.inr ⟨k, by have := h.hN; omega, rfl⟩
  have named : ∀ y (τ : ℕ ⊕ (Λ ⊕ Λ')), cv (exi ξ ξ' y) τ ≤ N1' - 1 → cv (exi ξ ξ' y) τ ∈ Cols N1' (XF (exi ξ ξ' y)) := by
    intro y τ k
    rcases τ with n | a
    · refine Or.inr ⟨n, ?_, rfl⟩
      have : (n : ℝ) ≤ N1' - 1 := k
      have : (n : ℝ) < N1' := by linarith
      exact (by exact_mod_cast this : n < N1').le
    · exact Or.inl (mem_XF.2 ⟨a, rfl⟩)
  have sg := fun y j (X : ℝ) (z : ℕ) => chord_sign (X := X) (h.ch y j) (Tr M1 j) z
  have Trb : ∀ j : Fin m, M1 + 2 ≤ Tr M1 j ∧ Tr M1 j + 2 ≤ M1 + 4 * m + 4 := by intro j; have := j.2; unfold Tr; omega
  -- a new cap has its holes in its three rows
  have rows : ∀ y j (X : ℝ) (z : ℕ), (chord (cv (exi ξ ξ' y) (q j 0)) (cv (exi ξ ξ' y) (q j 1)) (cv (exi ξ ξ' y) (q j 2)) (Tr M1 j)).F X z ≤ 0 → Tr M1 j ≤ z + 1 ∧ z ≤ Tr M1 j + 1 := by
    intro y j X z k
    rcases lt_or_eq_of_le k with k | k
    · rcases (sg y j X z).1.1 k with k | k <;> omega
    · rcases (sg y j X z).2.1 k with k | k <;> omega
  constructor
  · exact h.nm
  · -- the weak system
    intro y
    have S := K.sys y
    refine ⟨good' y, ?_, ?_, ?_, ?_, ?_⟩
    · rintro (i | j)
      · exact S.ell i
      · have D := (h.ch y j).D
        have c := h.ch y j
        refine ⟨by show 0 < 1 / _; positivity, one_pos, ?_⟩
        show 0 < (_ - _) ^ 2 / 4 / _
        have : 0 < cv (exi ξ ξ' y) (q j 1) - cv (exi ξ ξ' y) (q j 0) := by linarith [c.a, c.b, c.c]
        positivity
    · rintro (i | j) x z hx
      · refine S.I1 i x z ?_
        rcases hx with hx | hx
        · left; linarith
        · right; push_cast at hx; have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith
      · rcases hx with hx | hx
        · exact ch_right (h.ch y j) (by have := h.top y j; linarith)
        · refine ch_far (h.ch y j) ?_
          have : (Tr M1 j : ℝ) + 2 ≤ ((M1 + 4 * m + 4 : ℕ) : ℝ) := by exact_mod_cast (Trb j).2
          nlinarith
    · rintro (i | j)
      · obtain ⟨x, h1, z, h2, h3⟩ := S.I2hole i
        exact ⟨x, subcol y x h1, z, by omega, h3⟩
      · have c := h.ch y j
        refine ⟨cv (exi ξ ξ' y) (q j 2), named y _ (by have := h.top y j; linarith [c.b, c.c]), Tr M1 j, by have := (Trb j).2; omega, ?_⟩
        exact (sg y j _ _).1.2 (Or.inl ⟨rfl, c.a, by linarith [c.b, c.c]⟩)
    · intro i j ne x hx z hz hh
      rcases i with i | i <;> rcases j with j | j
      · have hh1 : (C y i).F x z < 0 := hh
        have zb : z < M1 := by
          by_contra k
          exact absurd (S.I1 i x z (Or.inr (by exact_mod_cast (not_lt.1 k)))) (not_lt.2 hh1.le)
        rcases colsub y x hx with k | k
        · exact S.I2 i j (fun e => ne (congrArg _ e)) x k z zb.le hh1
        · exact absurd (S.I1 i x z (Or.inl k)) (not_lt.2 hh1.le)
      · have hh1 : (C y i).F x z < 0 := hh
        have zb : z < M1 := by
          by_contra k
          exact absurd (S.I1 i x z (Or.inr (by exact_mod_cast (not_lt.1 k)))) (not_lt.2 hh1.le)
        refine not_le.1 fun k => ?_
        have := rows y j x z k
        have := Trb j
        omega
      · have r := rows y i x z (le_of_lt hh)
        have := Trb i
        exact S.I1 j x z (Or.inr (by exact_mod_cast (by omega : M1 ≤ z)))
      · refine not_le.1 fun k => ?_
        have r := rows y i x z (le_of_lt hh)
        have r' := rows y j x z k
        apply ne
        congr 1
        apply Fin.ext
        unfold Tr at r r'
        omega
    · rintro (i | j) e he
      · exact S.I3 i e fun x hx z hz k => he x (subcol y x hx) z (by omega) k
      · have c := h.ch y j
        have t := h.top y j
        have b := Trb j
        have c1 := c.a; have c2 := c.b; have c3 := c.c
        refine ch_I3 c e ?_ ?_ ?_ ?_
        · exact he _ (named y _ (by linarith)) (Tr M1 j) (by omega) ((sg y j _ _).2.2 (Or.inl ⟨rfl, Or.inl rfl⟩))
        · exact he _ (named y _ (by linarith)) (Tr M1 j) (by omega) ((sg y j _ _).2.2 (Or.inl ⟨rfl, Or.inr rfl⟩))
        · have := he _ (named y (q j 2) (by linarith)) (Tr M1 j + 1) (by omega) ((sg y j _ _).2.2 (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩))
          push_cast at this; exact this
        · obtain ⟨w, hw⟩ : ∃ w, Tr M1 j = w + 1 := ⟨Tr M1 j - 1, by omega⟩
          have := he _ (named y (q j 2) (by linarith)) w (by omega) ((sg y j _ _).2.2 (Or.inr ⟨Or.inr hw, Or.inl rfl⟩))
          have e1 : ((Tr M1 j : ℕ) : ℝ) - 1 = w := by rw [hw]; push_cast; ring
          rw [e1]; exact this
  · -- constant signs
    intro y y' i τ z
    rcases i with i | j
    · rcases new_col h y τ with ⟨σ, -, rfl⟩ | k
      · show ((C y i).F _ z < 0 ↔ (C y' i).F _ z < 0) ∧ ((C y i).F _ z = 0 ↔ (C y' i).F _ z = 0)
        rw [cv_up, cv_up]; exact K.same y y' i σ z
      · have k' : (N1 : ℝ) + 100 < cv (exi ξ ξ' y') τ := by
          have := h.nm.ordt y y' (.inl (N1 + 100)) τ (by show ((N1 + 100 : ℕ) : ℝ) < _; push_cast; exact k)
          have e : ((N1 + 100 : ℕ) : ℝ) < cv (exi ξ ξ' y') τ := this
          push_cast at e; exact e
        have p := posOld y i τ k z
        have p' := posOld y' i τ k' z
        exact ⟨⟨fun k => absurd k (not_lt.2 p.le), fun k => absurd k (not_lt.2 p'.le)⟩, ⟨fun k => absurd k p.ne', fun k => absurd k p'.ne'⟩⟩
    · show ((chord _ _ _ _).F _ z < 0 ↔ (chord _ _ _ _).F _ z < 0) ∧ ((chord _ _ _ _).F _ z = 0 ↔ (chord _ _ _ _).F _ z = 0)
      have O := h.nm.ordt_iff y y'
      have E := h.nm.eqt_iff y y'
      rw [(sg y j _ z).1, (sg y' j _ z).1, (sg y j _ z).2, (sg y' j _ z).2, O (q j 0) τ, O τ (q j 1), O (q j 2) τ, O τ (q j 3), E τ (q j 0), E τ (q j 1), E τ (q j 2), E τ (q j 3)]
      exact ⟨Iff.rfl, Iff.rfl⟩
  · -- the box
    intro y i τ z hh
    rcases i with i | j
    · rcases new_col h y τ with ⟨σ, -, rfl⟩ | k
      · have hh1 : (C y i).F (cv (exi ξ ξ' y) (up σ)) z < 0 := hh
        rw [cv_up] at hh1 ⊢
        obtain ⟨b1, b2, b3, b4⟩ := K.box y i σ z hh1
        exact ⟨b1, by linarith, b3, by omega⟩
      · exact absurd (posOld y i τ k z) (not_lt.2 (le_of_lt hh))
    · have r := rows y j _ z (le_of_lt hh)
      have b := Trb j
      have c := h.ch y j
      have t := h.top y j
      have p := cv_nonneg (y := y) h.nm (q j 0)
      have c1 := c.a; have c2 := c.b; have c3 := c.c
      have x12 : cv (exi ξ ξ' y) (q j 0) < cv (exi ξ ξ' y) τ ∧ cv (exi ξ ξ' y) τ < cv (exi ξ ξ' y) (q j 1) := by
        rcases (sg y j _ z).1.1 hh with ⟨-, k1, k2⟩ | ⟨-, k1, k2⟩
        · exact ⟨k1, k2⟩
        · constructor <;> linarith
      exact ⟨by linarith [x12.1], by linarith [x12.2], by omega, by omega⟩
  · -- different caps are two rows apart
    intro y i j τ τ' z z' hh hh' a b
    have oldz : ∀ (i : ι) τ (z : ℕ), (C y i).F (cv (exi ξ ξ' y) τ) z < 0 → z < M1 := by
      intro i τ z hh
      by_contra k
      exact absurd ((K.sys y).I1 i (cv (exi ξ ξ' y) τ) z (Or.inr (by exact_mod_cast (not_lt.1 k)))) (not_lt.2 hh.le)
    rcases i with i | i <;> rcases j with j | j
    · rcases new_col h y τ with ⟨σ, -, rfl⟩ | k
      · rcases new_col h y τ' with ⟨σ', -, rfl⟩ | k'
        · have hh1 : (C y i).F (cv (exi ξ ξ' y) (up σ)) z < 0 := hh
          have hh2 : (C y j).F (cv (exi ξ ξ' y) (up σ')) z' < 0 := hh'
          rw [cv_up] at hh1 hh2
          exact congrArg _ (K.sep y i j σ σ' z z' hh1 hh2 a b)
        · exact absurd (posOld y j τ' k' z') (not_lt.2 (le_of_lt hh'))
      · exact absurd (posOld y i τ k z) (not_lt.2 (le_of_lt hh))
    · exfalso
      have := oldz i τ z hh; have := rows y j _ z' (le_of_lt hh'); have := Trb j; omega
    · exfalso
      have := oldz j τ' z' hh'; have := rows y i _ z (le_of_lt hh); have := Trb i; omega
    · have r := rows y i _ z (le_of_lt hh)
      have r' := rows y j _ z' (le_of_lt hh')
      congr 1
      apply Fin.ext
      unfold Tr at r r'
      omega
  · -- different points
    intro y y' e
    exact K.inj y y' fun a => e (.inl a)
  · -- rigidity
    intro y B hB hcv hcap
    have Q := K.rigid y (fun σ => B (up σ)) (fun k hk => hB k (by have := h.hN; omega))
    suffices Q' : ∃ y', ∀ a, B (up (.inr a)) = pt (ξ y' a) by
      obtain ⟨y', hy'⟩ := Q'
      refine ⟨y', ?_⟩
      have new := h.solve y' B hB hy' ?_
      · rintro (a | b)
        · exact hy' a
        · exact new b
      · intro j
        obtain ⟨f, g, h1, h2⟩ := hcap (.inr j)
        have b := Trb j
        obtain ⟨p0, h0⟩ := h2 (Tr M1 j) (by omega)
        have z1 := h1 (q j 0) (Tr M1 j) ((sg y j _ _).2.2 (Or.inl ⟨rfl, Or.inl rfl⟩))
        have z2 := h1 (q j 1) (Tr M1 j) ((sg y j _ _).2.2 (Or.inl ⟨rfl, Or.inr rfl⟩))
        have z3 := h1 (q j 2) (Tr M1 j + 1) ((sg y j _ _).2.2 (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩))
        have z4 := h1 (q j 3) (Tr M1 j + 1) ((sg y j _ _).2.2 (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩))
        exact cross z1 z2 z3 z4 h0
    refine Q ?_ ?_
    · -- old neighbours are new neighbours
      rintro s t ⟨h1, h2, h3, h4⟩
      have upIn : ∀ {σ : ℕ ⊕ Λ}, In N1 σ → In N1' (up σ : ℕ ⊕ (Λ ⊕ Λ')) := by
        rintro (k | a) hk
        · show k ≤ N1' + 100; have : k ≤ N1 + 100 := hk; have := h.hN; omega
        · trivial
      have upinj : ∀ {σ σ' : ℕ ⊕ Λ}, (up σ : ℕ ⊕ (Λ ⊕ Λ')) = up σ' → σ = σ' := by
        rintro (k | a) (k' | a') e <;> simp [up] at e <;> rw [e]
      obtain ⟨u, v, w, k1, k2, k3⟩ := hcv (up s) (up t) ⟨upIn h1, upIn h2, by rw [cv_up, cv_up]; exact h3, by
        intro r hr ⟨r1, r2⟩
        rcases new_col h y r with ⟨σ, i, rfl⟩ | k
        · rw [cv_up, cv_up] at r1 r2; exact h4 σ i ⟨r1, r2⟩
        · have := cv_le (y := y) K.nm h2
          rw [cv_up] at r2; linarith⟩
      exact ⟨u, v, w, k1, k2, fun r hr n1 n2 => k3 (up r) (upIn hr) (fun e => n1 (upinj e)) (fun e => n2 (upinj e))⟩
    · intro i
      obtain ⟨f, g, h1, h2⟩ := hcap (.inl i)
      exact ⟨f, g, fun τ z e => h1 (up τ) z (by show (C y i).F (cv (exi ξ ξ' y) (up τ)) z = 0; rw [cv_up]; exact e), fun z hz => h2 z (by omega)⟩

end

end PT4.Per
