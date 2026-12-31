/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetLists.Weak

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
A BLOCK OF CAPS IN NEW ROWS ON A CORE. Let K be a core with M1 rows and let D y j (j in β) be further caps whose holes lie at named columns in the rows M1 < z < M1'; the signs at the named columns do not depend on y; two different caps have no holes at one column in rows with distance at most 1 and no holes in one row at neighbouring columns; each cap is known from its zeros at named columns. Then the caps of K together with the caps D are a weak core with M1' rows, the same columns and the same set Y.
A cap of K has its holes in rows < M1 and is > 0 in rows >= M1 (I1); a new cap is > 0 in rows <= M1. So old and new holes are at least two rows apart. Rigidity: the caps of K alone fix the points of the columns.

Notes on the statements. For all cores and all finite or infinite β. No hypothesis on the shape of the caps D beyond `Blk`.

=== STATEMENTS
* Blk, block : Let a core with M1 rows be given, and further caps with holes at named columns in the rows between M1 and M1', with signs at the named columns that do not depend on the parameter, holes that are not neighbours for two different caps, and each cap determined by its zeros at named columns (`Blk`). Then the caps of the core together with the further caps are a weak core with M1' rows, the same columns and the same parameters (`Core.block`).
-/

/-! # Facet lists: block

An extract: this file holds only a part of the declarations of a larger file. -/

open Module PT4.Red PT4.Arith PT4.Cls PT4.Per

namespace PT4.Fp

variable {Λ Y ι β : Type} [Fintype Λ] {N1 M1 M1' : ℕ} {pl : Λ → ℕ} {ξ : Y → Λ → ℝ} {C : Y → ι → Ell} {D : Y → β → Ell}

/-- the data of a block -/
structure Blk (N1 M1 M1' : ℕ) (ξ : Y → Λ → ℝ) (D : Y → β → Ell) : Prop where
  hM : M1 ≤ M1'
  ell : ∀ y j, 0 < (D y j).la ∧ 0 < (D y j).mu ∧ 0 < (D y j).rho
  I1 : ∀ y j, ∀ x z : ℝ, (N1 : ℝ) ≤ x ∨ (M1' : ℝ) ≤ z → 0 < (D y j).F x z
  low : ∀ y j τ, ∀ z : ℕ, z ≤ M1 → 0 < (D y j).F (cv (ξ y) τ) z
  hole : ∀ y j, ∃ τ, ∃ z : ℕ, (D y j).F (cv (ξ y) τ) z < 0
  dis : ∀ y i j τ, ∀ z : ℕ, i ≠ j → (D y i).F (cv (ξ y) τ) z < 0 → 0 < (D y j).F (cv (ξ y) τ) z
  lock : ∀ y j, ∀ e : Fin 5 → ℝ, (∀ τ, ∀ z : ℕ, cv (ξ y) τ ≤ N1 - 1 → (D y j).F (cv (ξ y) τ) z = 0 → e 0 + e 1 * cv (ξ y) τ + e 2 * cv (ξ y) τ ^ 2 + e 3 * z + e 4 * (z : ℝ) ^ 2 = 0) →
    ∃ k : ℝ, ∀ x z : ℝ, e 0 + e 1 * x + e 2 * x ^ 2 + e 3 * z + e 4 * z ^ 2 = k * (D y j).F x z
  same : ∀ y y' i τ, ∀ z : ℕ, ((D y i).F (cv (ξ y) τ) z < 0 ↔ (D y' i).F (cv (ξ y') τ) z < 0) ∧ ((D y i).F (cv (ξ y) τ) z = 0 ↔ (D y' i).F (cv (ξ y') τ) z = 0)
  box : ∀ y i τ, ∀ z : ℕ, (D y i).F (cv (ξ y) τ) z < 0 → 0 < cv (ξ y) τ ∧ cv (ξ y) τ ≤ N1 - 1 ∧ z + 1 ≤ M1'
  sep : ∀ y i j τ τ', ∀ z z' : ℕ, (D y i).F (cv (ξ y) τ) z < 0 → (D y j).F (cv (ξ y) τ') z' < 0 → ((τ = τ' ∧ z ≤ z' + 1 ∧ z' ≤ z + 1) ∨ (z = z' ∧ (Nxt N1 (ξ y) τ τ' ∨ Nxt N1 (ξ y) τ' τ))) → i = j

theorem named_col {y : Y} {τ : ℕ ⊕ Λ} (k : cv (ξ y) τ ≤ N1 - 1) : cv (ξ y) τ ∈ Cols N1 (XF (ξ y)) := by
  rcases τ with n | a
  · refine Or.inr ⟨n, ?_, rfl⟩
    have h1 : (n : ℝ) ≤ N1 - 1 := k
    have h2 : (n : ℝ) < N1 := by linarith
    exact (by exact_mod_cast h2 : n < N1).le
  · exact Or.inl (mem_XF.2 ⟨a, rfl⟩)

theorem col_named {y : Y} {x : ℝ} (hx : x ∈ Cols N1 (XF (ξ y))) : ∃ τ, x = cv (ξ y) τ := by
  rcases hx with hx | ⟨k, -, rfl⟩
  · obtain ⟨a, rfl⟩ := mem_XF.1 hx; exact ⟨.inr a, rfl⟩
  · exact ⟨.inl k, rfl⟩

theorem Core.block (K : Core N1 M1 pl ξ C) (B : Blk N1 M1 M1' ξ D) : WCore N1 M1' pl ξ fun y => Sum.elim (C y) (D y) := by
  have hMr : (M1 : ℝ) ≤ M1' := by exact_mod_cast B.hM
  have old : ∀ y (i : ι) (x : ℝ) (z : ℕ), (C y i).F x z ≤ 0 → z < M1 := fun y i x z hh => by
    by_contra k
    exact absurd ((K.sys y).I1 i x z (Or.inr (by exact_mod_cast (not_lt.1 k)))) (not_lt.2 hh)
  have new : ∀ y (j : β) τ (z : ℕ), (D y j).F (cv (ξ y) τ) z ≤ 0 → M1 < z ∧ z < M1' := fun y j τ z hh => by
    constructor
    · by_contra k; exact absurd (B.low y j τ z (not_lt.1 k)) (not_lt.2 hh)
    · by_contra k
      exact absurd (B.I1 y j (cv (ξ y) τ) z (Or.inr (by exact_mod_cast (not_lt.1 k)))) (not_lt.2 hh)
  have oldb : ∀ y (i : ι) τ (z : ℕ), (C y i).F (cv (ξ y) τ) z < 0 → z + 1 ≤ M1 := fun y i τ z hh => (K.box y i τ z hh).2.2.2
  constructor
  · exact K.nm
  · intro y
    have S := K.sys y
    refine ⟨S.hX, ?_, ?_, ?_, ?_, ?_⟩
    · rintro (i | j)
      · exact S.ell i
      · exact B.ell y j
    · rintro (i | j) x z hx
      · exact S.I1 i x z (hx.imp_right fun k => hMr.trans k)
      · exact B.I1 y j x z hx
    · rintro (i | j)
      · obtain ⟨x, h1, z, h2, h3⟩ := S.I2hole i
        exact ⟨x, h1, z, h2.trans B.hM, h3⟩
      · obtain ⟨τ, z, h⟩ := B.hole y j
        exact ⟨_, named_col (B.box y j τ z h).2.1, z, (new y j τ z h.le).2.le, h⟩
    · intro i j ne x hx z hz hh
      obtain ⟨τ, rfl⟩ := col_named hx
      rcases i with i | i <;> rcases j with j | j
      · exact S.I2 i j (fun e => ne (congrArg _ e)) _ hx z (old y i _ z (le_of_lt hh)).le hh
      · exact B.low y j τ z (old y i _ z (le_of_lt hh)).le
      · exact S.I1 j _ z (Or.inr (by exact_mod_cast (new y i τ z (le_of_lt hh)).1.le))
      · exact B.dis y i j τ z (fun e => ne (congrArg _ e)) hh
    · rintro (i | j) e he
      · exact S.I3 i e fun x hx z hz k => he x hx z (hz.trans B.hM) k
      · exact B.lock y j e fun τ z k1 k2 => he _ (named_col k1) z (new y j τ z k2.le).2.le k2
  · rintro y y' (i | j) τ z
    · exact K.same y y' i τ z
    · exact B.same y y' j τ z
  · rintro y (i | j) τ z hh
    · obtain ⟨b1, b2, b3, b4⟩ := K.box y i τ z hh
      exact ⟨b1, b2, b3, b4.trans B.hM⟩
    · obtain ⟨b1, b2, b3⟩ := B.box y j τ z hh
      have := (new y j τ z (le_of_lt hh)).1
      exact ⟨b1, b2, by omega, b3⟩
  · intro y i j τ τ' z z' hh hh' q
    have zz : z ≤ z' + 1 ∧ z' ≤ z + 1 := by
      rcases q with ⟨-, a, b⟩ | ⟨a, -⟩
      · exact ⟨a, b⟩
      · omega
    rcases i with i | i <;> rcases j with j | j
    · exact congrArg _ (K.sep y i j τ τ' z z' hh hh' zz.1 zz.2)
    · exfalso; have := oldb y i τ z hh; have := (new y j τ' z' (le_of_lt hh')).1; omega
    · exfalso; have := oldb y j τ' z' hh'; have := (new y i τ z (le_of_lt hh)).1; omega
    · exact congrArg _ (B.sep y i j τ τ' z z' hh hh' q)
  · exact K.inj
  · intro y A hA hcv hcap
    refine K.rigid y A hA hcv fun i => ?_
    obtain ⟨f, g, h1, h2⟩ := hcap (.inl i)
    exact ⟨f, g, h1, fun z hz => h2 z (hz.trans B.hM)⟩

end PT4.Fp
