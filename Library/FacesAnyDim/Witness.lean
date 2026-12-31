/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacesAnyDim.Exact
public import Library.MarkedFacesExact.Proof
public import Library.FacetFamilyEveryType.Good
public import Library.FacetFamilyEveryType.Depth
public import Library.FacetEveryType.Glue
public import Library.FacetFamilyEveryType.Regdef
public import Library.Restriction.Defs
public import Library.FacetFamilyNameless.Wide
public import Library.FacetFamilyEveryType.Reghost
public import Library.FacetFamilyEveryType.HostLemma
public import Library.FacetFamilyEveryType.Forms
public import Library.FacetFamilyEveryType.Statereg
public import Library.FacetLists.Two
public import Library.FacetEveryType.Alg
public import Library.FacetEveryType.HostDef
public import Library.FacetEveryType.Cut
public import Library.FacetEveryType.HostPol
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Library.AllDims.Base
public import Library.Universal.Imp
public import Library.FaceShapes.Face
public import Library.Restrict.Main
public import Library.AllDims.Main
public import Library.AllDims.Up
public import Library.Classes.Main
public import Library.Faces.Defs
public import Mathlib
public import Library.DimSix.Main
public import Library.Universal.Col
public import Library.PerClass.Core
public import Library.Joint.Exist
public import Library.Face.Pu
public import Library.Classes.Uniqueness
public import Library.Classes.Model
public import Library.Classes.Lattice
public import Library.Universal.Main
public import Library.PerClass.Lay
public import Library.PerClass.Copy

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

TESTS OF THEOREM A.
`two_faces_five`: `down` for the pentagon with no marked face gives a basic set S and a regular family W with one pentagon in each class; take the two families W and pyr(pyr W) over S. `false_whole`: a d-polytope whose marked face is the polytope has the shape of the face, so one class; take a constant family on two points. `false_empty`: a class space is not empty.

Notes on the statements. The witness meets all hypotheses of `FacesOccur 5`, with r = 2 and r = 4 and a family that is not constant. No cited theorem.

=== STATEMENTS
* two_faces_five : a 5-polytope with more than N vertices, uncountably many classes and two disjoint marked faces of the dimensions 2 and 4: a pentagon G and the double pyramid over the SAME pentagon G, in every realization; different classes have different pentagons.
* false_whole : "marked faces of dimension ≤ d" in the place of "< d" is FALSE, for each d
-/

/-! # Faces any dim: witness

An extract: this file holds only a part of the declarations of a larger file. -/

open MvPolynomial Module

namespace PT4.Dma

open PU6 (IsPolytope IsFace IsCombIso IsProjIso)

open PT4.G PT4.GConv PT4.Hd

/-! ## The witness for d = 5 -/
def wI : Bool → Type | false => Fin 5 | true => Option (Option (Fin 5))

def wr : Bool → ℕ | false => 2 | true => 4

noncomputable def wg : ∀ b, wI b → Fin (wr b) → ℝ | false => PT4.Dim3.par 5 | true => g7

instance : ∀ b, Finite (wI b) | false => inferInstanceAs (Finite (Fin 5)) | true => inferInstanceAs (Finite (Option (Option (Fin 5))))

noncomputable def wF {ν : Type} {S : Set (ν → ℝ)} (W : S → Real (PT4.Dim3.par 5)) : ∀ b, S → Real (wg b) | false => W | true => fun y => pyrR (pyrR (W y))

theorem pyr_reg {ν : Type} {S : Set (ν → ℝ)} {d : ℕ} {I : Type} {F : S → I → Fin d → ℝ} (hF : ∀ i a, Reg (Subtype.val : S → ν → ℝ) fun y => F y i a) (o : Option I) (a) : Reg (Subtype.val : S → ν → ℝ) fun y => pyr (F y) o a := by
  have c0 : Reg (Subtype.val : S → ν → ℝ) fun _ => (0 : ℝ) := by simpa using reg_const (Subtype.val : S → ν → ℝ) 0
  have c1 : Reg (Subtype.val : S → ν → ℝ) fun _ => (1 : ℝ) := by simpa using reg_const (Subtype.val : S → ν → ℝ) 1
  rcases o with _ | i <;> refine Fin.lastCases ?_ (fun a => ?_) a
  · simpa [pyr] using c1
  · simpa [pyr] using c0
  · simpa [pyr] using c0
  · simpa [pyr] using hF i a

/-- TWO MARKED FACES OF THE DIMENSIONS 2 AND 4 OF A 5-POLYTOPE, with a family that is not constant -/
theorem two_faces_five (N : ℕ) : ∃ (V : Type) (_ : Fintype V) (v : V → Fin 5 → ℝ) (e1 : Fin 5 → V) (e2 : Option (Option (Fin 5)) → V), N < Fintype.card V ∧ IsPolytope v ∧ Disjoint (Set.range e1) (Set.range e2) ∧ Uncountable (Cls v) ∧
    (∀ w : Real v, ∃ G : Real (PT4.Dim3.par 5), FaceAs G.1 w.1 e1 ∧ FaceAs (pyr (pyr G.1)) w.1 e2) ∧
    ∀ w w' : Real v, cl w ≠ cl w' → ¬ ∃ G : Real (PT4.Dim3.par 5), FaceAs G.1 w.1 e1 ∧ FaceAs G.1 w'.1 e1 := by
  have h5 := PT4.Dim3.par_poly 5 (by norm_num)
  have u5 : Uncountable (Cls (PT4.Dim3.par 5)) := PT4.Dim3.pentagon
  obtain ⟨ν, fν, S, -, Θ, a0, a1, -, a3, -⟩ := down h5 (J := Empty) (I := fun _ => Empty) (r := fun _ => 2) (g := fun _ _ _ => 0) (e := fun j => j.elim) fun j => j.elim
  obtain ⟨c1, W, c2, c3⟩ := id a3
  obtain ⟨V, fV, v, e, Th, b0, b1, b2, b3, -, b5⟩ := (theoremA 5 (by norm_num)).1 Bool wI wr wg (by rintro (_ | _) <;> simp [wr]) (by rintro (_ | _); exacts [h5, g7_poly]) ν S (wF W) a0 a1
    (by rintro (_ | _) i a; exacts [c3 i a, pyr_reg (F := fun y => pyr (W y).1) (fun i a => pyr_reg c3 i a) i a]) N
  have q1 : ∀ w : Real v, FaceAs (W (Th (cl w))).1 w.1 (e false) := fun w => b5 w false
  refine ⟨V, fV, v, e false, e true, b0, b1, b2 false true (by simp), (Th.toEquiv.trans Θ.symm).symm.injective.uncountable, fun w => ⟨W (Th (cl w)), q1 w, b5 w true⟩, fun w w' hw ⟨G, h1, h2⟩ => hw (Th.injective (Θ.symm.injective ?_))⟩
  rw [← c2, ← c2]
  exact cl_eq.2 (proj_trans ((q1 w).unique h1 (W _).2.1 G.2.1) (h2.unique (q1 w') G.2.1 (W _).2.1))

/-- "marked faces of dimension ≤ d" in the place of "< d" is FALSE, for each d -/
theorem false_whole (d : ℕ) : ¬ FacesOccurR (· ≤ d) d := fun h => by
  have hg := PT4.Dim.splx_poly d
  obtain ⟨V, fV, v, e, Th, -, a1, -, -, -, a4⟩ := h Unit (fun _ => Option (Fin d)) (fun _ => d) (fun _ => PT4.Dim.splx d) (fun _ => le_rfl) (fun _ => hg) _ Two (fun _ _ => base hg) two_basic two_ne (fun _ o a => by
    have : ∃ q : ℚ, PT4.Dim.splx d o a = q := by
      rcases o with _ | i
      · exact ⟨0, by simp [PT4.Dim.splx]⟩
      · by_cases h : a = i
        · subst h; exact ⟨1, by simp [PT4.Dim.splx]⟩
        · exact ⟨0, by simp [PT4.Dim.splx, h]⟩
    obtain ⟨q, hq⟩ := this
    show Reg _ fun _ => PT4.Dim.splx d o a
    rw [hq]; exact reg_const _ q) 0
  exact absurd (two_const hg a1 ((Nat.card_congr Th.toEquiv).trans two_card) fun w => a4 w ()).1 (lt_irrefl _)

end PT4.Dma
