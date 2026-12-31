/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Classes.Lattice
public import Library.PerClass.Core
public import Library.Joint.Exist
public import Library.Face.Pu
public import Library.Classes.Uniqueness
public import Library.Classes.Model
public import Library.Classes.Main
public import Library.Restriction.Defs
public import Library.Universal.Main
public import Mathlib
public import Library.DimSix.Main
public import Library.Universal.Col
public import Library.Faces.Defs
public import Library.PerClass.Copy
public import Library.PerClass.Lay
public import Library.Universal.Imp

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

THE HOST OF A CORE CAN BE MADE WIDER. A core with the width N1 is a core with each larger width; the names, places, columns, caps and the row bound M1 do not change (`wide`).
New columns are the integers m with N1 + 100 < m <= N1' + 100. There all caps are > 0 by (I1), so no new hole. Cells with the value 0 are still there, so (I3) and the holes stay. Rigidity: a point list on the larger set gives one on the smaller set; two neighbours of the smaller set are neighbours in the larger one, because the new columns lie to the right of all others.

=== STATEMENTS
* wide : A core with the width N1 is a core with the width N1 + u for each u, with the same names, places, columns, caps and rows (`wide`).
-/

/-! # Restrict no names: wide

An extract: this file holds only a part of the declarations of a larger file. -/

open Module PT4.Red PT4.Arith PT4.Cls PT4.Gf PT4.Per PT4.Topo

namespace PT4.Ng

section

variable {Λ Y ι : Type} [Fintype Λ] {N1 M1 : ℕ} {pl : Λ → ℕ} {ξ : Y → Λ → ℝ} {C : Y → ι → Ell}

theorem wide (h : Core N1 M1 pl ξ C) (u : ℕ) : Core (N1 + u) M1 pl ξ C := by
  have u0 : (0 : ℝ) ≤ u := Nat.cast_nonneg u
  have mono : ∀ x : ℝ, ((N1 + u : ℕ) : ℝ) ≤ x → (N1 : ℝ) ≤ x := fun x hx => by push_cast at hx; linarith
  have nm : Names (N1 + u) pl ξ := ⟨fun a => by have := h.nm.pl4 a; omega, h.nm.od, h.nm.bd, h.nm.ord, h.nm.inx⟩
  refine ⟨nm, fun y => ?_, h.same, fun y i τ z hz => ?_, h.sep, h.inj, fun y B h1 h2 h3 => h.rigid y B (fun m hm => h1 m (by omega)) (fun s t hst => ?_) h3⟩
  · have S := h.sys y
    have sub : ∀ x ∈ Cols N1 (XF (ξ y)), x ∈ Cols (N1 + u) (XF (ξ y)) := by
      rintro x (hx | ⟨m, hm, rfl⟩)
      · exact Or.inl hx
      · exact Or.inr ⟨m, by omega, rfl⟩
    refine ⟨fun x hx => ?_, S.ell, fun i x z k => S.I1 i x z (k.imp (mono x) id), fun i => ?_, fun i j ne x hx z hz hh => ?_, fun i e he => S.I3 i e fun x hx z hz => he x (sub x hx) z hz⟩
    · obtain ⟨a, b, c⟩ := S.hX x hx
      exact ⟨a, by push_cast; linarith, c⟩
    · obtain ⟨x, hx, z, hz, q⟩ := S.I2hole i
      exact ⟨x, sub x hx, z, hz, q⟩
    · refine S.I2 i j ne x ?_ z hz hh
      rcases hx with hx | ⟨m, hm, rfl⟩
      · exact Or.inl hx
      · refine Or.inr ⟨m, ?_, rfl⟩
        by_contra k
        exact absurd hh (not_lt.2 (S.I1 i m z (Or.inl (by exact_mod_cast (not_le.1 k).le))).le)
  · obtain ⟨a, b, c⟩ := h.box y i τ z hz
    exact ⟨a, by push_cast; linarith, c⟩
  · obtain ⟨i1, i2, lt, nb⟩ := hst
    have up : ∀ r : ℕ ⊕ Λ, In N1 r → In (N1 + u) r := by
      rintro (m | a) k
      · show m ≤ N1 + u + 100
        have : m ≤ N1 + 100 := k
        omega
      · trivial
    obtain ⟨a, b, c, e1, e2, e3⟩ := h2 s t ⟨up s i1, up t i2, lt, fun r hr k => by
      refine nb r ?_ k
      rcases r with m | a
      · show m ≤ N1 + 100
        have := cv_le (y := y) h.nm i2
        have q : (m : ℝ) < cv (ξ y) t := k.2
        have : (m : ℝ) < ((N1 + 100 : ℕ) : ℝ) := by push_cast; linarith
        exact (by exact_mod_cast this : m < N1 + 100).le
      · trivial⟩
    exact ⟨a, b, c, e1, e2, fun r hr => e3 r (up r hr)⟩

end

end PT4.Ng
