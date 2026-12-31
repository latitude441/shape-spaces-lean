/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.AllDims.Up
public import Library.AllDims.Four
public import Library.Universal.Normal
public import Library.Joint.Fam
public import Library.Joint.Exist
public import Library.Face.Pu
public import Library.Classes.Uniqueness
public import Library.Classes.Model
public import Mathlib
public import Library.DimSix.Main
public import Library.Face.System
public import Library.AlgebraicReal.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

Exactly k projective classes in each dimension d ≥ 4, with names and without; k ≥ 2 classes occur exactly in the dimensions d ≥ 4; and the topological and the regular form of the transfer theorem, with the classification of the restriction maps in each dimension d ≥ 4.

No hypothesis is left.

Notes on the statements. `k_occurs_iff`: for each k ≥ 2 and EVERY d (also d = 0, 1, 2). In `G1Reg_dim`, `classification_dim` the hypothesis for dimension 4 is written out and is not proved here.

=== STATEMENTS
* k_occurs_iff, k_classes_dim : Words. A d-polytope is given by the finite list of its vertices: points v_i of R^d in convex position (each point is a vertex, no point twice) that span R^d affinely; the vertices have names i in V. A face is the set of the vertices where an affine form that is >= 0 on all of them is 0. A realization of v is a d-polytope w with the same names and the same faces. Two realizations are in one class WITH NAMES if a projective map that is defined on the whole first polytope (positive factors) carries each vertex to the vertex with the same name; in one class WITHOUT NAMES if a projective map that is defined on the whole first polytope carries its vertices to those of the other in some matching. Reflections are allowed. A class is over a subfield L of R if SOME member has all coordinates in L. An algebraic polygon is a convex polygon in R^2 with real algebraic coordinates. "A list e of vertices is a face, projectively equivalent to F" means: e has each vertex once, its vertices are the vertex set of a face, and an injective linear map carries each (1,F_i) to a positive multiple of (1,w_e(i)). The pyramid over v: the points (v_i, 0) of R^(d+1) and one new point, the apex (0,..,0,1), with the new name `none`. (1) for each d the following two are the same: (i) for every algebraic polygon F, every k >= 1 and every N there is a d-polytope v with more than N vertices, with exactly k classes with names, and with one list e of its vertices, one for each vertex of F, such that in EVERY realization of v the list e is a face, projectively equivalent to F with this matching; (ii) d >= 4. (2) `k_occurs_iff`: let k >= 2. A d-polytope with exactly k classes with names exists if and only if d >= 4. (3) `k_occurs_iff0`: let k >= 2. A d-polytope with exactly k classes without names exists if and only if d >= 4.
* comp' : Regular functions are closed under composition
-/

/-! # All dims

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.G

open PU6 (IsPolytope IsFace IsCombIso IsProjIso)

/-! ## 1. (D) Exactly k classes -/
/-- (D) for each d ≥ 4, k ≥ 1 and N: a d-polytope with more than N vertices, exactly k projective classes with names and exactly k without names -/
theorem k_classes_dim (d : ℕ) (hd : 4 ≤ d) (k : ℕ) (hk : 1 ≤ k) (N : ℕ) : ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsPolytope v ∧
    Nat.card (Cls v) = k ∧ Nat.card (Cls0 v) = k := transfer_count hd (kClasses k hk N)

/-- (D) exactly k ≥ 2 classes with names occur in dimension d if and only if d ≥ 4 -/
theorem k_occurs_iff (d k : ℕ) (hk : 2 ≤ k) : (∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), IsPolytope v ∧ Nat.card (Cls v) = k) ↔ 4 ≤ d := by
  constructor
  · rintro ⟨V, _, v, hv, h⟩
    by_contra hd
    exact (PT4.Dim3.never_k (by omega) v hv k hk).1 h
  · intro hd
    obtain ⟨V, fV, v, -, h1, h2, -⟩ := k_classes_dim d hd k (by omega) 0
    exact ⟨V, fV, v, h1, h2⟩

/-! ## 3. (E) The regular form -/
theorem Reg.add' {X ν : Type} {co : X → ν → ℝ} {f g : X → ℝ} (hf : Reg co f) (hg : Reg co g) : Reg co fun x => f x + g x := by
  obtain ⟨p, q, h⟩ := hf
  obtain ⟨p', q', h'⟩ := hg
  refine ⟨p * q' + q * p', q * q', fun x => ⟨by rw [map_mul]; exact mul_ne_zero (h x).1 (h' x).1, ?_⟩⟩
  show f x + g x = _
  rw [(h x).2, (h' x).2, div_add_div _ _ (h x).1 (h' x).1]; simp only [map_mul, map_add]

theorem Reg.div' {X ν : Type} {co : X → ν → ℝ} {f g : X → ℝ} (hf : Reg co f) (hg : Reg co g) (h0 : ∀ x, g x ≠ 0) : Reg co fun x => f x / g x := by
  obtain ⟨p, q, h⟩ := hf
  obtain ⟨p', q', h'⟩ := hg
  have n : ∀ x, MvPolynomial.aeval (co x) p' ≠ 0 := fun x h1 => h0 x (by rw [(h' x).2, h1, zero_div])
  refine ⟨p * q', q * p', fun x => ⟨by rw [map_mul]; exact mul_ne_zero (h x).1 (n x), ?_⟩⟩
  show f x / g x = _
  rw [(h x).2, (h' x).2, div_div_div_eq]; simp only [map_mul]

/-- regular functions are closed under composition -/
theorem Reg.comp' {X Y ν μ : Type} {co : X → ν → ℝ} {co' : Y → μ → ℝ} {m : X → Y} (hm : ∀ n, Reg co fun x => co' (m x) n) {f : Y → ℝ} (hf : Reg co' f) :
    Reg co fun x => f (m x) := by
  have pol : ∀ p : MvPolynomial μ ℚ, Reg co fun x => MvPolynomial.aeval (co' (m x)) p := fun p => by
    induction p using MvPolynomial.induction_on with
    | C a => simpa using reg_const co a
    | add p q hp hq => simpa only [map_add] using hp.add' hq
    | mul_X p n hp => simpa only [map_mul, MvPolynomial.aeval_X] using PT4.GConv.reg_mul hp (hm n)
  obtain ⟨p, q, h⟩ := hf
  have : (fun x => f (m x)) = fun x => MvPolynomial.aeval (co' (m x)) p / MvPolynomial.aeval (co' (m x)) q := funext fun x => (h (m x)).2
  rw [this]
  exact (pol p).div' (pol q) fun x => (h (m x)).1

end PT4.G
