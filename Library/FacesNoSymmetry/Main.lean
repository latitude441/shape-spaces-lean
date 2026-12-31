/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacesAnyDim.Main
public import Library.RestrictNoNames.Free
public import Library.FacesNoSymmetry.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
`faces_nosym : FacesNoSymAll`, no hypothesis, a conjunction of three: (1) for each d >= 4 `FacesNoSym d`; (2) for each d `FacesNoSymOnly d`; (3) `FacesNoSym d` holds if and only if d >= 4.

Finitely many separate marked faces on a polytope without a symmetry, in every dimension d >= 4; classes without names.
(1) As for `PT4.Dma.faces_occur`: pyramids make each face a facet (`pyr_to`), the blocks are added (`list_top`), and the glue gives the polytopes; the glue is now `glueAllN`, whose polytopes have no automorphism but the identity. Then two realizations that are projectively equivalent by ANY bijection of the names are equivalent with the names (`NamesFree.of_noSym`): let s be a bijection such that w' with the names changed by s is projectively w; w and w' have the faces of v, so s is an automorphism of v, so s is the identity. So the classes without names are the classes with names, also as spaces (`free0`). (2) is the clause (ii) with the same remark. (3) `FacesNoSym d` implies `FacesOccur d`, which is false for d <= 3 (`theoremA_range`).

Notes on the statements. EVERY realization w of v is meant. J can be empty, S is any non-empty basic set. No cited theorem, no hypothesis, no table.

=== STATEMENTS
* faces_nosym : A d-polytope is given by the finite list of its vertices in R^d (convex position, affine span R^d, each listed once); the vertices have names. A REALIZATION of v is any d-polytope in R^d with the same names and the same faces as v, not only one near v. A CLASS WITH NAMES of v is a class of realizations under projective maps that are defined on the whole polytope and carry each vertex to the vertex with the same name; reflections are allowed. A CLASS WITHOUT NAMES is a class of realizations under such maps that carry the vertices to the vertices by some bijection of the names. Cl(v) and Cl0(v) are the spaces of the classes with and without names, each with the quotient topology of the space of the realizations. v HAS NO SYMMETRY: the identity is the only bijection of the names of v with itself that carries faces to faces, in both directions. BASIC set: all real solutions of finitely many polynomial equations and strict inequalities with rational coefficients, in finitely many coordinates. REGULAR over Q: ONE quotient of two polynomials with rational coefficients, whose denominator has no zero on the set. A class is OVER a subfield L of R if SOME realization in it has all coordinates in L. A marked face of w of shape G is a list e of different vertices of w, one for each name of G, that is the set of all vertices of a face of w, projectively equivalent to G vertex by vertex (G can have a smaller dimension than w). (i) Let J be a finite set (it can be empty); for each j in J let g_j be a polytope of a dimension r_j < d. Let S be a non-empty basic set, F_j(y), y in S, realizations of g_j with coordinates regular over Q in y, and N a number. There are a d-polytope v with more than N vertices, lists e_j that are pairwise disjoint, a homeomorphism T from Cl(v) to S and a homeomorphism T0 from Cl0(v) to S, such that: (a) in EVERY realization w of v and for each j the list e_j is a face of w with the shape F_j(T(class of w)); T is regular over Q in both directions (there is a regular choice of a realization for each point of S); a class with names is over L exactly if all coordinates of its point are in L; (b) v has no symmetry; (c) T0 of the class without names of w is T of the class with names of w; two realizations of v are projectively equivalent by some bijection of the names exactly if T has the same value on both. (ii) For each d-polytope v WITHOUT A SYMMETRY and with finitely many marked faces of the shapes of realizations of g_j (these can overlap and have any dimension) there are such S, F_j, T, T0, with (a) and (c). For each natural number d: the clause (i) of statement 1 for d holds if and only if d >= 4. For each N there is a 5-polytope v with more than N vertices, without a symmetry, with uncountably many classes WITHOUT names, and two disjoint lists e1 (5 names) and e2 (7 names), such that in every realization w of v there is a realization G of the pentagon with the vertices (i, i^2), i = 0, .., 4, such that e1 is a face of w of the shape G and e2 is a face of w of the shape of the pyramid over the pyramid over the same G (dimension 4); and if two realizations are not projectively equivalent by any bijection of the names, then their marked pentagons are not projectively equivalent by a map that keeps the names.
* nameless_of : No symmetry gives the clause on the classes without names
* occurs_topN : Finitely many families of D-polytopes as disjoint marked faces of one (D+1)-polytope without a symmetry
* occur : It contains clause (i) of the theorem `faces_any_dim` in Library/FacesAnyDim/Main.lean
-/

/-! # Faces no symmetry

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Ns

export PT4.G (Real)

open PT4.Dm PT4.Fp PT4.Jc PT4.G PT4.GConv PT4.Dma

open PT4Fin (Eh hom)

open PT4.Hd (same)

open PU6 (IsPolytope IsFace IsCombIso IsProjIso)

/-! ## 1. The statements -/
/-- v has no symmetry; the map Th0 of the classes WITHOUT names is the map Th of the classes with names; two realizations are projectively equivalent by some bijection of the names exactly if Th has the same value on both -/
def Nameless {d : ℕ} {ν V : Type} {S : Set (ν → ℝ)} (v : V → Fin d → ℝ) (Th : Cls v ≃ₜ S) (Th0 : Cls0 v ≃ₜ S) : Prop :=
  NoSym v ∧ (∀ w : Real v, Th0 (cl0 w) = Th (cl w)) ∧ ∀ w w' : Real v, PU6.ProjEquiv w.1 w'.1 ↔ Th (cl w) = Th (cl w')

/-- clause (i) of the theorem `faces_any_dim` in Library/FacesAnyDim/Main.lean with a polytope v without a symmetry, and the classes without names -/
def FacesNoSym (d : ℕ) : Prop := ∀ (J : Type) [Finite J] (I : J → Type) [∀ j, Finite (I j)] (r : J → ℕ) (g : ∀ j, I j → Fin (r j) → ℝ), (∀ j, r j < d) → (∀ j, IsPolytope (g j)) →
  ∀ (ν : Type) [Finite ν] (S : Set (ν → ℝ)) (F : ∀ j, S → Real (g j)), PT4.G.Basic S → S.Nonempty → (∀ j i a, PT4.G.Reg (Subtype.val : S → ν → ℝ) fun y => (F j y).1 i a) → ∀ N : ℕ,
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (e : ∀ j, I j → V) (Th : Cls v ≃ₜ S) (Th0 : Cls0 v ≃ₜ S), N < Fintype.card V ∧ IsPolytope v ∧ PT4.G.Apart e ∧ IsFacesMap F v e Th ∧ Nameless v Th Th0

/-- clause (ii) of the theorem `faces_any_dim` in Library/FacesAnyDim/Main.lean for the polytopes without a symmetry: nothing else occurs -/
def FacesNoSymOnly (d : ℕ) : Prop := ∀ (J : Type) [Finite J] (I : J → Type) (r : J → ℕ) (g : ∀ j, I j → Fin (r j) → ℝ), (∀ j, IsPolytope (g j)) →
  ∀ (V : Type) [Finite V] (v : V → Fin d → ℝ) (e : ∀ j, I j → V), IsPolytope v → (∀ j, ∃ G : Real (g j), FaceAs G.1 v (e j)) → NoSym v →
    ∃ (ν : Type) (_ : Finite ν) (S : Set (ν → ℝ)) (F : ∀ j, S → Real (g j)) (Th : Cls v ≃ₜ S) (Th0 : Cls0 v ≃ₜ S), PT4.G.Basic S ∧ S.Nonempty ∧ (∀ j i a, PT4.G.Reg (Subtype.val : S → ν → ℝ) fun y => (F j y).1 i a) ∧ IsFacesMap F v e Th ∧ Nameless v Th Th0

def FacesNoSymAll : Prop := (∀ d, 4 ≤ d → FacesNoSym d) ∧ (∀ d, FacesNoSymOnly d) ∧ ∀ d, FacesNoSym d ↔ 4 ≤ d

/-! ## 2. The proofs -/
/-- no symmetry gives the clause on the classes without names -/
theorem nameless_of {d : ℕ} {ν V : Type} {S : Set (ν → ℝ)} {v : V → Fin d → ℝ} (h : NoSym v) (Th : Cls v ≃ₜ S) : ∃ Th0 : Cls0 v ≃ₜ S, Nameless v Th Th0 := by
  have h7 := NamesFree.of_noSym h
  obtain ⟨F, hF⟩ := h7.free0
  exact ⟨F.trans Th, h, fun w => congrArg Th (hF w), fun w w' => ⟨fun q => congrArg Th (h7 w w' q), fun q => ⟨_, cl_eq.1 (Th.injective q)⟩⟩⟩

/-- finitely many families of D-polytopes as disjoint marked faces of one (D+1)-polytope without a symmetry -/
theorem occurs_topN {D : ℕ} (hD : 3 ≤ D) {J : Type} [Finite J] {I : J → Type} [∀ j, Finite (I j)] {g : ∀ j, I j → Fin D → ℝ} {ν : Type} [Finite ν] {S : Set (ν → ℝ)} (F : ∀ j, S → Real (g j)) (hS : PT4.G.Basic S) (hne : S.Nonempty)
    (hF : ∀ j i a, PT4.G.Reg (Subtype.val : S → ν → ℝ) fun y => (F j y).1 i a) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin (D + 1) → ℝ) (e : ∀ j, I j → V) (Th : Cls v ≃ₜ S), N < Fintype.card V ∧ IsPolytope v ∧ PT4.G.Apart e ∧ IsFacesMap F v e Th ∧ NoSym v := by
  have := Fintype.ofFinite ν
  obtain ⟨E, P, hS⟩ := hS
  have hS : S = PT4.Ari.Basic E P := hS
  subst hS
  obtain ⟨A, G, Φ, _, _, _, x, l, Z, e, T, Q, m, d⟩ := list_top (D := D) (by omega) hne J I (fun j y => (F j y).1) (fun j y => (F j y).2.1) (fun j => (same (F j)).2) hF
  obtain ⟨V, fV, q, k, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, ns, a11⟩ := PT4.Jc.Ns.glueAllN D hD ν E P hne A G Φ x l Z T N
  obtain ⟨y0, hy0⟩ := hne
  obtain ⟨Θ, b1, b2⟩ := a11 ⟨y0, hy0⟩
  refine ⟨V, fV, q ⟨y0, hy0⟩, fun j => k ∘ e j, Θ, a2, a3 _, fun i j hij => ?_, ⟨b1, b1.fields, fun w j => ?_⟩, ns _⟩
  · refine Set.disjoint_left.2 ?_; rintro _ ⟨o, rfl⟩ ⟨o', h⟩
    exact Set.disjoint_left.1 (d i j hij) ⟨o, rfl⟩ ⟨o', a1 h⟩
  · have h := (b2 w _).1 rfl
    set y := Θ (cl w)
    obtain ⟨T0, c, t1, -⟩ := a7 y V w.1 (Equiv.refl V) h
    obtain ⟨φ, c', p1, p2⟩ := (m j).shp y
    obtain ⟨f, hf⟩ := (m j).fac
    refine ⟨a1.comp (m j).inj, ?_, T0.symm.toLinearMap ∘ₗ φ, fun o => c' o * (c (e j o))⁻¹, T0.symm.injective.comp p1, fun o => ⟨mul_pos (p2 o).1 (inv_pos.2 (t1 _).1), ?_⟩⟩
    · have r := a8 (Set.range (e j)) (fun v hv => by
        obtain ⟨o, rfl⟩ := (hf v).1 (hv f (by rintro _ ⟨o, rfl⟩; exact (hf _).2 ⟨o, rfl⟩))
        exact ⟨_, ⟨o, rfl⟩, rfl⟩) y
      have r := (proj_comb h _).1 r
      rwa [show (Equiv.refl V) '' (k '' Set.range (e j)) = Set.range (k ∘ e j) by rw [Set.range_comp]; simp] at r
    · have p := (p2 o).2
      have t := (t1 (e j o)).2
      have c0 := (t1 (e j o)).1.ne'
      show T0.symm (φ (hom (F j y).1 o)) = _
      rw [p, map_smul, mul_smul]; congr 1
      rw [LinearEquiv.symm_apply_eq, map_smul]
      change _ = _ • T0 (hom w.1 ((Equiv.refl V) (k (e j o))))
      rw [t, smul_smul, inv_mul_cancel₀ c0, one_smul]

/-- (1) -/
theorem faces_nosym_occur {d : ℕ} (hd : 4 ≤ d) : FacesNoSym d := by
  obtain ⟨D, rfl⟩ : ∃ D, d = D + 1 := ⟨d - 1, by omega⟩
  intro J _ I _ r g hr hg ν _ S F hS hne hF N
  choose I' fI g' F' b a1 a2 a3 using fun j => pyr_to (Nat.lt_succ_iff.1 (hr j)) (hg j) (F j) (hF j)
  obtain ⟨V, fV, v, e, Th, c1, c2, c3, ⟨c4, c5, c6⟩, c7⟩ := occurs_topN (by omega) F' hS hne a2 N
  obtain ⟨Th0, h0⟩ := nameless_of c7 Th
  refine ⟨V, fV, v, fun j => e j ∘ b j, Th, Th0, c1, c2, fun i j hij => ?_, ⟨c4, c5, fun w j => PT4.Fd.FaceAs.trans (ε := b j) (e := e j) (a3 j _) (c6 w j)⟩, h0⟩
  exact Set.disjoint_of_subset (Set.range_comp_subset_range _ _) (Set.range_comp_subset_range _ _) (c3 i j hij)

/-- (2) -/
theorem faces_nosym_only (d : ℕ) : FacesNoSymOnly d := by
  intro J _ I r g hg V _ v e hv h ns
  obtain ⟨ν, fν, S, F, Th, a0, a1, a2, a3⟩ := faces_only d J I r g hg V v e hv h
  obtain ⟨Th0, h0⟩ := nameless_of ns Th
  exact ⟨ν, fν, S, F, Th, Th0, a0, a1, a2, a3, h0⟩

/-- it contains clause (i) of the theorem `faces_any_dim` in Library/FacesAnyDim/Main.lean -/
theorem FacesNoSym.occur {d : ℕ} (h : FacesNoSym d) : FacesOccur d := by
  intro J _ I _ r g hr hg ν _ S F hS hne hF N
  obtain ⟨V, fV, v, e, Th, -, c1, c2, c3, c4, -⟩ := h J I r g hr hg ν S F hS hne hF N
  exact ⟨V, fV, v, e, Th, c1, c2, c3, c4⟩

/-- THE THEOREM -/
theorem faces_nosym : FacesNoSymAll := ⟨fun _ => faces_nosym_occur, faces_nosym_only, fun d => ⟨fun h => (theoremA_range d).1 h.occur, faces_nosym_occur⟩⟩

end PT4.Ns
