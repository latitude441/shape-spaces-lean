/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacesNoSymmetry.Main
public import Library.Polytopes.FacetShapeSets
public import Library.FieldCounts.Base
public import Library.KFields.Conv
public import Library.KFields.Fin

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
`FieldsTheorem` and `LeastFields`; `corollary_C` is both.

Prescribed fields and prescribed marked faces (Corollary C).
`shape_over`: let e be a marked face of type g of v and let the class of w be over L. By the converse (`PT4.Dma.faces_only`) there are a homeomorphism Th from the classes to a basic set S and a regular family F on S with F(Th(class of w)) the shape of e in w, and the class is over L exactly if Th(class) has its coordinates in L. A regular function over Q has values in L at such a point. The shape is unique up to a projective map. "Only if" of C: take L = K_i. "If" of C: replace F_ij by the projectively equivalent G_ij with coordinates in K_i. Let a_i be a primitive element of K_i. The points x_i = (i, a_i, all coordinates of all G_ij) of a finite real space have algebraic coordinates and different first coordinates, so the set S of these k points is basic over Q. The G_ij are coordinates of the points, so they are a regular family on S. The theorem on marked faces without a symmetry (`PT4.Ns.faces_nosym`) gives v. The class i is over L exactly if x_i has coordinates in L, that is, exactly if a_i is in L, that is, exactly if K_i is in L. `LeastFields`: the `least_field` gives a least field of each class; the `num_field` gives its finite degree when the number of the classes is finite.

Notes on the statements. The hypothesis that F_ij, i = 1, .., k, have the same faces is explicit. No cited theorem.

=== STATEMENTS
* corollary_C : The file proves two statements as one theorem, `corollary_C`; its two parts are statement_C and statement_C_least in this order. A d-POLYTOPE is given by the finite list of its vertices in R^d (convex position, affine span R^d, each vertex listed once); the vertices have names. A FACE is the set of the names of the vertices where an affine function that is >= 0 on all vertices is 0. A REALIZATION of v is any d-polytope in R^d with the same names and the same faces as v. CLASS WITH NAMES: two realizations are in one class if a linear bijection of R x R^d carries each vector (1, vertex) to a positive multiple of the vector (1, vertex) with the same name. CLASS WITHOUT NAMES: the same, but by any bijection of the names. PROJECTIVELY EQUIVALENT, WITH NAMES: in one class with names. MARKED FACE of w: a list e of different names, one for each vertex of a given r-polytope G, such that these names are the names of a face of w. It has the SHAPE G if an injective linear map R x R^r -> R x R^d carries each (1, vertex i of G) to a positive multiple of (1, vertex e(i) of w). NO SYMMETRY: each bijection of the names that carries faces to faces, in both directions, is the identity. A class with names is OVER a subfield L of R if it has a realization with all coordinates in L. Statement C: Let d >= 4 and k >= 1. Let K_1, .., K_k be subfields of R of finite degree over Q; some of them can be equal. Let J be a finite set. For each j in J let F_1j, .., F_kj be polytopes of one dimension r_j < d with the same names and the same faces. Then (a) and (b) are equivalent. (a) For each N there are a d-polytope v with more than N vertices and without a symmetry, a numbering c_1, .., c_k of all its classes with names (each class once), and marked faces e_j (j in J) of v that are pairwise disjoint, such that: v has exactly k classes without names; for each i and each subfield L of R, c_i is over L if and only if L contains K_i; for all i and j, the marked face e_j has the shape F_ij in every realization of the class c_i. (b) For all i and j, F_ij is projectively equivalent, with names, to a polytope with all coordinates in K_i. Statement on least fields: Let v be a d-polytope (any d) with finitely many classes with names. For each class c with names there is a subfield K of R of finite degree over Q such that, for each subfield L of R, c is over L if and only if L contains K. Read with care: - r_j can be 0. J can be empty. - v depends on N and on all the data.
* shape_over : a marked face of a realization over L has a shape over L
-/

/-! # Marked faces: number fields

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.Cor

export PT4.G (Real)

end PT4.Cor

open Module PT4.G

namespace PT4.Cor

open PU6 (IsPolytope IsCombIso IsProjIso)

open PT4.Dma (IsFacesMap faces_only)

/-- a marked face of a realization over L has a shape over L -/
theorem shape_over {J : Type} [Finite J] {I : J → Type} {r : J → ℕ} {g : ∀ j, I j → Fin (r j) → ℝ} (hg : ∀ j, IsPolytope (g j)) {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ} (hv : IsPolytope v)
    {e : ∀ j, I j → V} (h : ∀ j, ∃ G : Real (g j), FaceAs G.1 v (e j)) (w : Real v) (L : Subfield ℝ) (hL : Over (cl w) L) (j : J) {G : I j → Fin (r j) → ℝ} (hG : IsPolytope G) (hf : FaceAs G w.1 (e j)) :
    ∃ G' : I j → Fin (r j) → ℝ, (∀ x a, G' x a ∈ L) ∧ IsProjIso G G' (Equiv.refl _) := by
  obtain ⟨ν, _, S, F, Th, -, -, hF, -, h2, h3⟩ := faces_only d J I r g hg V v e hv h
  exact ⟨(F j (Th (cl w))).1, fun x a => PT4.GConv.reg_field (hF j x a) L ((h2 (cl w) L).1 hL), hf.unique (h3 w j) hG (F j _).2.1⟩

/-- PRESCRIBED FIELDS AND PRESCRIBED MARKED FACES. K i: the field of the class number i; F i j: the shape of the marked face j in the class number i -/
def FieldsPrescribed (d k : ℕ) (K : Fin k → Subfield ℝ) (J : Type) (I : J → Type) (r : J → ℕ) (F : Fin k → ∀ j, I j → Fin (r j) → ℝ) : Prop :=
  ∀ N : ℕ, ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (e : ∀ j, I j → V) (c : Fin k ≃ Cls v),
    N < Fintype.card V ∧ IsPolytope v ∧ NoSym v ∧ Nonempty (Cls0 v ≃ Fin k) ∧ (∀ i (L : Subfield ℝ), Over (c i) L ↔ K i ≤ L) ∧ Apart e ∧ ∀ i j (w : Real v), cl w = c i → FaceAs (F i j) w.1 (e j)

/-- COROLLARY C, first part -/
def FieldsTheorem : Prop :=
  ∀ (d k : ℕ), 4 ≤ d → 1 ≤ k → ∀ (K : Fin k → Subfield ℝ), (∀ i, FiniteDimensional ℚ (K i)) → ∀ (J : Type) [Finite J] (I : J → Type) [∀ j, Finite (I j)] (r : J → ℕ), (∀ j, r j < d) →
    ∀ F : Fin k → ∀ j, I j → Fin (r j) → ℝ, (∀ i j, IsPolytope (F i j)) → (∀ i i' j, IsCombIso (F i j) (F i' j) (Equiv.refl _)) →
      (FieldsPrescribed d k K J I r F ↔ ∀ i j, ∃ G : I j → Fin (r j) → ℝ, (∀ x a, G x a ∈ K i) ∧ IsProjIso (F i j) G (Equiv.refl _))

/-- COROLLARY C, second part: finitely many classes have least fields of finite degree -/
def LeastFields : Prop :=
  ∀ (d : ℕ) (V : Type) [Finite V] (v : V → Fin d → ℝ), IsPolytope v → Finite (Cls v) → ∀ c : Cls v, ∃ K : Subfield ℝ, FiniteDimensional ℚ K ∧ ∀ L : Subfield ℝ, Over c L ↔ K ≤ L

theorem fields_theorem : FieldsTheorem := by
  intro d k hd hk K hK J _ I _ r hr F hP hT
  constructor
  · intro h i j
    obtain ⟨V, fV, v, e, c, -, hv, -, -, hc, -, hf⟩ := h 0
    obtain ⟨w, hw⟩ := cl_surj (c i)
    have h1 : ∀ j, ∃ G : Real (F i j), FaceAs G.1 v (e j) := fun j =>
      ⟨⟨F (c.symm (cl (base hv))) j, hP _ _, hT _ _ _⟩, hf _ j (base hv) (by simp)⟩
    exact shape_over (fun j => hP i j) hv h1 w (K i) (by rw [hw]; exact (hc i _).2 le_rfl) j (hP i j) (hf i j w hw)
  · intro h N
    choose G hG hp using h
    choose a ha ha' using fun i => have := hK i; PT4.Gf.prim (K i)
    have al : ∀ i, ∀ z ∈ K i, IsAlgebraic ℚ z := fun i z hz => by
      have := hK i
      have := (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (⟨z, hz⟩ : K i)).algHom ((K i).subtype.toRatAlgHom)
      exact this
    let x : Fin k → (Unit ⊕ Σ j, I j × Fin (r j)) → ℝ := fun i => Sum.elim (fun _ => a i) fun p => G i p.1 p.2.1 p.2.2
    have hx : ∀ i n, IsAlgebraic ℚ (x i n) := by
      rintro i (n | p)
      · exact ha i
      · exact al i _ (hG i _ _ _)
    let S := Set.range (pts x)
    let q : Fin k ≃ S := Equiv.ofInjective _ (pts_inj x)
    let i0 : Fin k := ⟨0, by omega⟩
    have gP : ∀ i j, IsPolytope (G i j) := fun i j => PT4.GConv.proj_poly (hP i j) (hp i j)
    have gT : ∀ i i' j, IsCombIso (G i j) (G i' j) (Equiv.refl _) := fun i i' j => by
      simpa using comb_trans (comb_symm (proj_comb (hp i j))) (comb_trans (hT i i' j) (proj_comb (hp i' j)))
    let W : ∀ j, S → Real (G i0 j) := fun j y => ⟨G (q.symm y) j, gP _ _, gT _ _ _⟩
    have hW : ∀ j x' b, PT4.G.Reg (Subtype.val : S → _ → ℝ) fun y => (W j y).1 x' b := fun j x' b =>
      ⟨MvPolynomial.X (some (.inr ⟨j, x', b⟩)), 1, fun y => ⟨by simp, by
        obtain ⟨i, rfl⟩ := q.surjective y
        show G (q.symm (q i)) j x' b = _
        rw [q.symm_apply_apply]
        simp only [MvPolynomial.aeval_X, map_one, div_one]; rfl⟩⟩
    obtain ⟨V, fV, v, e, Th, Th0, b1, b2, b3, ⟨-, b4, b5⟩, b6, -, -⟩ := PT4.Ns.faces_nosym.1 d hd J I r (G i0) hr (gP i0) _ S W (basic_points x hx) ⟨_, i0, rfl⟩ hW N
    refine ⟨V, fV, v, e, q.trans Th.toEquiv.symm, b1, b2, b6, ⟨Th0.toEquiv.trans q.symm⟩, fun i L => ?_, b3, fun i j w hw => ?_⟩
    · have e1 : Th ((q.trans Th.toEquiv.symm) i) = q i := Th.apply_symm_apply _
      rw [b4, e1, ← ha' i L]
      constructor
      · exact fun h => h (some (.inl ()))
      · rintro h (_ | (_ | p))
        · exact natCast_mem L _
        · exact h
        · exact (ha' i L).1 h (hG i _ _ _)
    · have e1 : Th (cl w) = q i := by rw [hw]; exact Th.apply_symm_apply _
      have h1 := b5 w j
      rw [e1] at h1
      have h2 : (W j (q i)).1 = G i j := by show G (q.symm (q i)) j = _; rw [q.symm_apply_apply]
      rw [h2] at h1
      exact h1.source (hp i j)

theorem least_fields : LeastFields := by
  intro d V _ v hv hf c
  have := Fintype.ofFinite V
  obtain ⟨s, -, hs⟩ := PT4.Fc.least_field hv c
  obtain ⟨w, rfl⟩ := cl_surj c
  refine ⟨Subfield.closure s, ?_, hs⟩
  choose rp hrp using fun c : Cls v => cl_surj c
  refine (PT4.Gf.num_field v (fun c : Cls v => (rp c).1) (fun u hu hvu => ⟨cl ⟨u, hu, hvu⟩, cl_eq.1 (hrp _)⟩) w.1 w.2.1 w.2.2).2 _ fun L a ha hp hL => (hs L).1 ?_
  exact ⟨⟨a, ha, by simpa using comb_trans w.2.2 (proj_comb hp)⟩, cl_eq.2 (proj_symm hp), hL⟩

/-- COROLLARY C -/
theorem corollary_C : FieldsTheorem ∧ LeastFields := ⟨fields_theorem, least_fields⟩

end PT4.Cor
