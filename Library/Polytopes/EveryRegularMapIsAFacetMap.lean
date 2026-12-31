/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacesNoSymmetry.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
`every_map : EveryMap`, no hypothesis, a conjunction of seven: (1) the restriction map to a marked face exists and is one map; (2) for d: each finite list of regular maps from one non-empty basic set into the class spaces of ANY polytopes of dimensions < d is the list of the restriction maps of one d-polytope to disjoint marked faces; true if and only if d >= 4; (3) for d = D + 1: each regular map between two basic sets, the first one not empty, is the restriction map of a d-polytope to a facet, both without a symmetry, with and without names; true if and only if d >= 5; (4) for d >= 5 a map between two basic sets is such a restriction map if and only if it is regular; (5) in every dimension each restriction map is regular, in all coordinate systems; (6) each infinite sequence of regular maps occurs by facets of facets, from the first dimension D on, if and only if D >= 4; (7) the same for each diagram with levels (each finite rooted tree is one).

Every regular map is a restriction map.
(1) `faces_only` gives a regular family G(y) for the marked face; two realizations of q that are the same face of w are in one class. (2) Let W_j be the regular choice of the coordinate system of q_j. F_j(x) = W_j(p_j(x)) is a regular family of realizations of q_j, so the face lattice does not change; the theorem `PT4.Ns.faces_nosym_occur` gives v, and in every realization of the class of x the face e_j is W_j(p_j(x)).
(3) The same theorem in dimension d - 1 without marked faces gives a polytope with the space T; then (2). This polytope is changed to the facet of P itself, which has the same faces (`retype`). Without a symmetry the classes without names are the classes with names (`NamesFree.of_noSym`). (4) is (3) and (5). (5) x -> W(x) -> Th(class of W(x)) -> G -> its point is a composition of regular maps. (7) Repeat (2), level by level; (6) is the case of one node on each level. RANGE in (2), (3), (6), (7): take two points and the identity; a polytope of dimension <= 3 never has exactly two classes (`k_occurs_iff`).

Notes on the statements. EVERY realization of P is meant. No cited theorem, no hypothesis, no table.

=== STATEMENTS
* every_map : SETTING. A d-polytope is given by the finite list of its vertices in R^d (convex position, affine span R^d, each listed once); the vertices have names. A REALIZATION of v is any d-polytope in R^d with the same names and the same faces as v, not only one near v. A CLASS WITH NAMES of v is a class of realizations under projective maps that are defined on the whole polytope and carry each vertex to the vertex with the same name; reflections are allowed. A CLASS WITHOUT NAMES is a class of realizations under such maps that carry the vertices to the vertices by some bijection of the names. M(v) and M0(v) are the spaces of ALL classes with and without names, each with the quotient topology of the space of the realizations. v HAS NO SYMMETRY: the identity is the only bijection of the names of v with itself that carries faces to faces, in both directions. BASIC SET: all real solutions of finitely many polynomial equations and strict inequalities with rational coefficients. REGULAR over Q: a function on a set is regular if it is ONE quotient of two polynomials with rational coefficients whose denominator has no zero on the set; a map into R^n is regular if each of its coordinates is. A COORDINATE SYSTEM of v on S is a homeomorphism T from M(v) to S (S itself, a subset of some R^m), regular over Q in both directions: T(class of w) is regular in the coordinates of the realization w, and there is a choice of one realization in each class, whose coordinates are regular on S. In the statements where we say FULL coordinate system, moreover: for each subfield L of R a class has a member with all coordinates in L exactly if all coordinates of its point are in L. MARKED FACE. Let q be an r-polytope. "The list e is the face G of w" means: e is a list of different vertices of w, one for each name of q, it is the set of all vertices of a face of w, and this face is projectively equivalent to G, vertex by vertex. e is a marked face of v OF THE TYPE OF q if it is the face G of v for some realization G of q. RESTRICTION MAP. A map res from M(v) to M(q) is the restriction map to e if for EVERY realization w of v there is a realization G of q such that e is the face G of w, and for EACH such G the map res carries the class of w to the class of G. For classes without names: the same with M0(v) and M0(q) (the list e stays a list with names). NOT SAID: that P or Q is unique or small; a bound on the number of vertices; which pairs (S, T) belong to one given polytope; the joint position of two marked faces (each one is seen up to its own projective map); in statements 6 and 7, that the polytope q_i ITSELF is the facet of q_(i+1): the facet has the type of q_i, and it is a realization of q_i; in statement 7, that two ways from one node to another give the same map; anything for empty S; priority. READ WITH CARE. The equivalences 2, 3, 6, 7 deny the sentence for small d only as a sentence for all data. A facet is here a marked face Q of dimension d - 1 of a d-polytope. Let q be an r-polytope and v a d-polytope with finitely many vertices, and e a marked face of v of the type of q. Then there is exactly one restriction map from M(v) to M(q) to e. For each natural number d these are equivalent: d >= 4; and the sentence: let J be a finite set (it can be empty), for each j in J let q_j be ANY polytope of a dimension r_j < d with finitely many vertices, with ANY coordinate system Psi_j on a set T_j; let S be a non-empty basic set, p_j regular maps from S to T_j, and N a number; then there are a d-polytope v with more than N vertices and without a symmetry, pairwise disjoint lists e_j, and a full coordinate system Theta of v on S, such that the restriction map to e_j is p_j in these coordinates: Psi_j(res_j(c)) = p_j(Theta(c)) for all classes c of v. Let d = D + 1. These are equivalent: d >= 5; and the sentence: for all basic sets S and T, S not empty, each regular map p from S to T and each number N there are a d-polytope P and a (d-1)-polytope Q, each with more than N vertices and each without a symmetry, a list e such that e is the face Q of P (so Q is a facet of P), a full coordinate system Theta of P on S and a full coordinate system Psi of Q on T, such that the restriction map to e is p: Psi(res(c)) = p(Theta(c)) for all classes c of P. The same holds with the names forgotten: there are homeomorphisms Theta0 from M0(P) to S and Psi0 from M0(Q) to T with Theta0(class of w without names) = Theta(class of w), the same for Psi0, and a restriction map res0 from M0(P) to M0(Q) with Psi0(res0(c)) = p(Theta0(c)). Let d >= 5, S and T basic sets, S not empty, and p ANY map from S to T. There are a d-polytope P, a (d-1)-polytope Q, a list e that is the face Q of P, and full coordinate systems of P on S and of Q on T in which the restriction map is p, if and only if p is regular over Q. Let q be an r-polytope and v a d-polytope with finitely many vertices, with ANY coordinate systems Theta on a set S and Psi on a set T, and let res be the restriction map to a list e. Then the map x -> Psi(res(Theta^(-1)(x))) from S to T is regular over Q. For each natural number D these are equivalent: D >= 4; and the sentence: for non-empty basic sets S_0, S_1, S_2, .. (an infinite list), regular maps p_i from S_(i+1) to S_i and a number N there are polytopes q_i of dimension D + i, each with more than N vertices and without a symmetry, full coordinate systems of q_i on S_i, and lists e_i of vertices of q_(i+1), such that the restriction map from M(q_(i+1)) to M(q_i) to e_i is p_i, for all i at once. For each natural number D these are equivalent: D >= 4; and the sentence: let there be levels i = 0, 1, 2, .., at each level a set A_i of nodes (any set, it can be empty), at each node a non-empty basic set, and for each node b of level i + 1 finitely many arrows from b to nodes of level i (two arrows can have the same end), each arrow with a regular map from the set of b to the set of its end; and let N be a number. Then there are a polytope of dimension D + i for each node of level i, with more than N vertices and without a symmetry, a full coordinate system of it on the set of the node, and for each arrow of a node b a marked face of the polytope of b, of the type of the polytope at the end of the arrow, such that the marked faces of the arrows of one b are pairwise disjoint and each restriction map is the map of the arrow. For each N there are a 5-polytope P and a facet Q of P, each with more than N vertices and without a symmetry, such that P has exactly one class and Q exactly two, with names and also without names, and there is a realization G of Q such that in NO realization of P the marked facet is G. In no dimension D + 1 there are a polytope P with finitely many vertices, a facet Q of P and full coordinate systems of both on the real line in which the restriction map is x -> |x|.
* cl_of_face : Two realizations of q that are the same marked face are in one class
* res_of : a map of the classes with a member of each class for each w gives the restriction map
* retype : The type of a realization g of q is the type of q
* space : Each non-empty basic set is the class space of a polytope without a symmetry, for each d ≥ 4
* restricts0 : The classes without names, for polytopes without a symmetry
* reg : a restriction map to a facet is regular
* tower : (6) for D follows from (7) for D
-/

/-! # Polytopes: every regular map is a facet map

An extract: this file holds only a part of the declarations of a larger file. -/

open MvPolynomial

set_option linter.unusedSectionVars false

namespace PT4.Mp

export PT4.G (Real)

open PT4.G PT4.Dma PT4.Ns

open PU6 (IsPolytope IsFace IsCombIso IsProjIso)

/-! ## 1. The statements -/
/-- p is regular over ℚ: each coordinate of p x is ONE quotient of two polynomials over ℚ in the coordinates of x, and the denominator has no zero on S -/
def RegMap {m n : Type} {S : Set (m → ℝ)} {T : Set (n → ℝ)} (p : S → T) : Prop := ∀ k, Reg (Subtype.val : S → m → ℝ) fun x => (p x).1 k

/-- Θ is a coordinate system: regular over ℚ in both directions, and a class is over L exactly if its point is -/
def Chart {V n : Type} {d : ℕ} {v : V → Fin d → ℝ} {S : Set (n → ℝ)} (Θ : Cls v ≃ₜ S) : Prop := Biregular Θ.toEquiv ∧ ∀ (c : Cls v) (L : Subfield ℝ), Over c L ↔ ∀ k, (Θ c).1 k ∈ L

/-- ρ is the restriction map to the marked face e of the type of q: in EVERY realization w of v the list e is a face that is projectively a realization G of q, and ρ carries the class of w to the class of each such G -/
def IsRes {I V : Type} {r d : ℕ} (q : I → Fin r → ℝ) (v : V → Fin d → ℝ) (e : I → V) (ρ : Cls v → Cls q) : Prop :=
  ∀ w : Real v, (∃ G : Real q, FaceAs G.1 w.1 e) ∧ ∀ G : Real q, FaceAs G.1 w.1 e → ρ (cl w) = cl G

/-- the same for the classes without names -/
def IsRes0 {I V : Type} {r d : ℕ} (q : I → Fin r → ℝ) (v : V → Fin d → ℝ) (e : I → V) (ρ : Cls0 v → Cls0 q) : Prop :=
  ∀ w : Real v, (∃ G : Real q, FaceAs G.1 w.1 e) ∧ ∀ G : Real q, FaceAs G.1 w.1 e → ρ (cl0 w) = cl0 G

/-- (1) the restriction map to a marked face exists, and it is one map -/
def ResExists : Prop := ∀ (d r : ℕ) (I V : Type) [Finite V] (q : I → Fin r → ℝ) (v : V → Fin d → ℝ) (e : I → V), IsPolytope q → IsPolytope v → (∃ G : Real q, FaceAs G.1 v e) → ∃! ρ : Cls v → Cls q, IsRes q v e ρ

/-- (2) for d: regular maps p j from ONE basic set S into the class spaces of ANY finite list of polytopes q j of dimensions < d, in ANY coordinate systems Ψ j of these, are the restriction maps of one d-polytope to disjoint marked faces -/
def MapsOccur (d : ℕ) : Prop := ∀ (J : Type) [Finite J] (I : J → Type) [∀ j, Finite (I j)] (r : J → ℕ) (q : ∀ j, I j → Fin (r j) → ℝ), (∀ j, r j < d) → (∀ j, IsPolytope (q j)) →
  ∀ (n : J → Type) (T : ∀ j, Set (n j → ℝ)) (Ψ : ∀ j, Cls (q j) ≃ₜ T j), (∀ j, Biregular (Ψ j).toEquiv) →
  ∀ (m : Type) [Finite m] (S : Set (m → ℝ)) (p : ∀ j, S → T j), Basic S → S.Nonempty → (∀ j, RegMap (p j)) → ∀ N : ℕ,
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (e : ∀ j, I j → V) (Θ : Cls v ≃ₜ S) (ρ : ∀ j, Cls v → Cls (q j)),
      N < Fintype.card V ∧ IsPolytope v ∧ NoSym v ∧ Apart e ∧ Chart Θ ∧ ∀ j, IsRes (q j) v (e j) (ρ j) ∧ ∀ c, Ψ j (ρ j c) = p j (Θ c)

/-- p : S → T is the restriction map of the (D+1)-polytope v to its facet e, which is the D-polytope q, in coordinate systems Θ of v on S and Ψ of q on T -/
def Restricts {m n : Type} {S : Set (m → ℝ)} {T : Set (n → ℝ)} (p : S → T) {D : ℕ} {I V : Type} (q : I → Fin D → ℝ) (v : V → Fin (D + 1) → ℝ) (e : I → V) (Θ : Cls v ≃ₜ S) (Ψ : Cls q ≃ₜ T) : Prop :=
  IsPolytope q ∧ IsPolytope v ∧ FaceAs q v e ∧ Chart Θ ∧ Chart Ψ ∧ ∃ ρ : Cls v → Cls q, IsRes q v e ρ ∧ ∀ c, Ψ (ρ c) = p (Θ c)

/-- the same without names: Θ and Ψ are maps of the classes without names -/
def Restricts0 {m n : Type} {S : Set (m → ℝ)} {T : Set (n → ℝ)} (p : S → T) {D : ℕ} {I V : Type} (q : I → Fin D → ℝ) (v : V → Fin (D + 1) → ℝ) (e : I → V) (Θ : Cls v ≃ₜ S) (Ψ : Cls q ≃ₜ T) : Prop :=
  ∃ (Θ0 : Cls0 v ≃ₜ S) (Ψ0 : Cls0 q ≃ₜ T) (ρ0 : Cls0 v → Cls0 q), (∀ w, Θ0 (cl0 w) = Θ (cl w)) ∧ (∀ w, Ψ0 (cl0 w) = Ψ (cl w)) ∧ IsRes0 q v e ρ0 ∧ ∀ c, Ψ0 (ρ0 c) = p (Θ0 c)

/-- (3) for d = D + 1: EVERY regular map between two basic sets, the first one non-empty, is the restriction map of a (D+1)-polytope without a symmetry to a facet without a symmetry, with and without names -/
def AnyMap (D : ℕ) : Prop := ∀ (m n : Type) [Finite m] [Finite n] (S : Set (m → ℝ)) (T : Set (n → ℝ)), Basic S → S.Nonempty → Basic T → ∀ p : S → T, RegMap p → ∀ N : ℕ,
  ∃ (I V : Type) (_ : Fintype I) (_ : Fintype V) (q : I → Fin D → ℝ) (v : V → Fin (D + 1) → ℝ) (e : I → V) (Θ : Cls v ≃ₜ S) (Ψ : Cls q ≃ₜ T),
    N < Fintype.card I ∧ N < Fintype.card V ∧ Restricts p q v e Θ Ψ ∧ NoSym v ∧ NoSym q ∧ Restricts0 p q v e Θ Ψ

/-- (4) for d = D + 1: a map p between two basic sets, the first one not empty, is the restriction map of a (D+1)-polytope to a facet, in some coordinate systems, if and only if p is regular -/
def Exact (D : ℕ) : Prop := ∀ (m n : Type) [Finite m] [Finite n] (S : Set (m → ℝ)) (T : Set (n → ℝ)), Basic S → S.Nonempty → Basic T → ∀ p : S → T,
  (∃ (I V : Type) (_ : Finite I) (_ : Finite V) (q : I → Fin D → ℝ) (v : V → Fin (D + 1) → ℝ) (e : I → V) (Θ : Cls v ≃ₜ S) (Ψ : Cls q ≃ₜ T), Restricts p q v e Θ Ψ) ↔ RegMap p

/-- (5) in every dimension, for each marked face of any dimension and ALL coordinate systems, the restriction map is regular -/
def ResRegular : Prop := ∀ (d r : ℕ) (I V : Type) [Finite V] (q : I → Fin r → ℝ) (v : V → Fin d → ℝ) (e : I → V), IsPolytope q → IsPolytope v →
  ∀ (m n : Type) (S : Set (m → ℝ)) (T : Set (n → ℝ)) (Θ : Cls v ≃ₜ S) (Ψ : Cls q ≃ₜ T), Biregular Θ.toEquiv → Biregular Ψ.toEquiv → ∀ ρ, IsRes q v e ρ → RegMap fun x => Ψ (ρ (Θ.symm x))

/-- (6) for the first dimension D: each infinite sequence .. → S 2 → S 1 → S 0 of regular maps occurs by polytopes q i of dimension D + i, where q i has the type of a facet of q (i+1) -/
def Tower (D : ℕ) : Prop := ∀ (n : ℕ → Type) [∀ i, Finite (n i)] (S : ∀ i, Set (n i → ℝ)) (p : ∀ i, S (i + 1) → S i), (∀ i, Basic (S i)) → (∀ i, (S i).Nonempty) → (∀ i, RegMap (p i)) → ∀ N : ℕ,
  ∃ (I : ℕ → Type) (_ : ∀ i, Fintype (I i)) (q : ∀ i, I i → Fin (D + i) → ℝ) (e : ∀ i, I i → I (i + 1)) (Θ : ∀ i, Cls (q i) ≃ₜ S i) (ρ : ∀ i, Cls (q (i + 1)) → Cls (q i)),
    ∀ i, N < Fintype.card (I i) ∧ IsPolytope (q i) ∧ NoSym (q i) ∧ Chart (Θ i) ∧ IsRes (q i) (q (i + 1)) (e i) (ρ i) ∧ ∀ c, Θ i (ρ i c) = p i (Θ (i + 1) c)

/-- (7) for the first dimension D: levels i = 0, 1, 2, ..; A i is the set of the nodes of level i, and each node a has a non-empty basic set S i a; each node b of level i + 1 has finitely many arrows k : K i b, the arrow k goes to the
node s i b k of level i and has a regular map p i b k. Then there are polytopes q i a of dimension D + i with the class spaces S i a, and for the arrows of each b pairwise disjoint marked facets of q (i+1) b, of the types of the ends of
the arrows, with the restriction maps p i b k -/
def Diagrams (D : ℕ) : Prop := ∀ (A : ℕ → Type) (n : ∀ i, A i → Type) [∀ i a, Finite (n i a)] (S : ∀ i a, Set (n i a → ℝ)) (K : ∀ i, A (i + 1) → Type) [∀ i b, Finite (K i b)] (s : ∀ i b, K i b → A i)
    (p : ∀ i b k, S (i + 1) b → S i (s i b k)), (∀ i a, Basic (S i a)) → (∀ i a, (S i a).Nonempty) → (∀ i b k, RegMap (p i b k)) → ∀ N : ℕ,
  ∃ (I : ∀ i, A i → Type) (_ : ∀ i a, Fintype (I i a)) (q : ∀ i a, I i a → Fin (D + i) → ℝ) (e : ∀ i b k, I i (s i b k) → I (i + 1) b) (Θ : ∀ i a, Cls (q i a) ≃ₜ S i a) (ρ : ∀ i b k, Cls (q (i + 1) b) → Cls (q i (s i b k))),
    (∀ i a, N < Fintype.card (I i a) ∧ IsPolytope (q i a) ∧ NoSym (q i a) ∧ Chart (Θ i a)) ∧ (∀ i b, Apart (e i b)) ∧
      ∀ i b k, IsRes (q i (s i b k)) (q (i + 1) b) (e i b k) (ρ i b k) ∧ ∀ c, Θ i (s i b k) (ρ i b k c) = p i b k (Θ (i + 1) b c)

def EveryMap : Prop := ResExists ∧ (∀ d, MapsOccur d ↔ 4 ≤ d) ∧ (∀ D, AnyMap D ↔ 5 ≤ D + 1) ∧ (∀ D, 5 ≤ D + 1 → Exact D) ∧ ResRegular ∧ (∀ D, Tower D ↔ 4 ≤ D) ∧ ∀ D, Diagrams D ↔ 4 ≤ D

section

variable {I V : Type} {r d : ℕ} {q : I → Fin r → ℝ} {v : V → Fin d → ℝ} {e : I → V}

/-- two realizations of q that are the same marked face are in one class -/
theorem cl_of_face {w : V → Fin d → ℝ} {G G' : Real q} (h : FaceAs G.1 w e) (h' : FaceAs G'.1 w e) : cl G = cl G' := cl_eq.2 (h.unique h' G.2.1 G'.2.1)

/-- a map of the classes with a member of each class for each w gives the restriction map -/
theorem res_of (ρ : Cls v → Cls q) (h : ∀ w : Real v, ∃ G : Real q, FaceAs G.1 w.1 e ∧ ρ (cl w) = cl G) : IsRes q v e ρ := fun w => by
  obtain ⟨G, h1, h2⟩ := h w
  exact ⟨⟨G, h1⟩, fun G' h' => h2.trans (cl_of_face h1 h')⟩

theorem IsRes.unique {ρ ρ' : Cls v → Cls q} (h : IsRes q v e ρ) (h' : IsRes q v e ρ') : ρ = ρ' := funext fun c => by
  obtain ⟨w, rfl⟩ := cl_surj c
  obtain ⟨⟨G, hG⟩, a⟩ := h w
  rw [a G hG, (h' w).2 G hG]

/-- the restriction is a map -/
theorem res_exists : ResExists := by
  intro d r I V _ q v e hq hv h
  obtain ⟨ν, _, S, F, Th, -, -, -, -, -, h3⟩ := faces_only d Unit (fun _ => I) (fun _ => r) (fun _ => q) (fun _ => hq) V v (fun _ => e) hv fun _ => h
  have a : IsRes q v e fun c => cl (F () (Th c)) := res_of _ fun w => ⟨_, h3 w (), rfl⟩
  exact ⟨_, a, fun ρ h => h.unique a⟩

/-- each restriction map is regular -/
theorem res_regular : ResRegular := by
  intro d r I V _ q v e hq hv m n S T Θ Ψ hΘ hΨ ρ hρ
  obtain ⟨ν, _, S', F, Th, -, -, h1, h2, -, h3⟩ := faces_only d Unit (fun _ => I) (fun _ => r) (fun _ => q) (fun _ => hq) V v (fun _ => e) hv fun _ => (hρ (base hv)).1
  obtain ⟨-, W, hW, hWr⟩ := hΘ
  intro k
  have a : ∀ x, Ψ (ρ (Θ.symm x)) = Ψ (cl (F () (Th (cl (W x))))) := fun x => by
    rw [← (hρ (W x)).2 _ (h3 (W x) ()), hW]; rfl
  have b : (fun x : S => (Ψ (ρ (Θ.symm x))).1 k) = fun x => (Ψ (cl (F () (Th (cl (W x)))))).1 k := funext fun x => by rw [a]
  show Reg _ fun x : S => (Ψ (ρ (Θ.symm x))).1 k
  rw [b]
  refine Reg.comp' (co' := coord (v := v)) (m := W) (fun i => hWr i.1 i.2) (f := fun w => (Ψ (cl (F () (Th (cl w))))).1 k) ?_
  refine Reg.comp' (co' := (Subtype.val : S' → ν → ℝ)) (m := fun w => Th (cl w)) (fun i => h2.1 i) (f := fun y => (Ψ (cl (F () y))).1 k) ?_
  exact Reg.comp' (co' := coord (v := q)) (m := fun y => F () y) (fun i => h1 () i.1 i.2) (hΨ.1 k)

/-! ## 3. Another member of the type in the place of q -/
/-- the type of a realization g of q is the type of q -/
theorem retype {n : Type} {T : Set (n → ℝ)} (g : Real q) {Ψ : Cls q ≃ₜ T} (hΨ : Chart Ψ) : ∃ Φ : Cls g.1 ≃ₜ T, Chart Φ ∧ ∀ (G : Real g.1) (G' : Real q), G.1 = G'.1 → Φ (cl G) = Ψ (cl G') := by
  let a : Real g.1 → Real q := fun w => ⟨w.1, w.2.1, comb_trans g.2.2 w.2.2⟩
  let b : Real q → Real g.1 := fun w => ⟨w.1, w.2.1, comb_trans (comb_symm g.2.2) w.2.2⟩
  have ca : Continuous a := Continuous.subtype_mk continuous_subtype_val _
  have cb : Continuous b := Continuous.subtype_mk continuous_subtype_val _
  let A : Cls g.1 → Cls q := Quotient.lift (s := setoid g.1) (fun w => cl (a w)) fun w w' h => cl_eq.2 h
  let B : Cls q → Cls g.1 := Quotient.lift (s := setoid q) (fun w => cl (b w)) fun w w' h => cl_eq.2 h
  let H : Cls g.1 ≃ₜ Cls q := ⟨⟨A, B, fun c => by obtain ⟨w, rfl⟩ := cl_surj c; rfl, fun c => by obtain ⟨w, rfl⟩ := cl_surj c; rfl⟩,
    continuous_quot_lift _ (continuous_quot_mk.comp ca), continuous_quot_lift _ (continuous_quot_mk.comp cb)⟩
  have hA : ∀ w, H (cl w) = cl (a w) := fun w => rfl
  obtain ⟨⟨h1, W, h2, h3⟩, h4⟩ := hΨ
  refine ⟨H.trans Ψ, ⟨⟨fun k => (h1 k).elim fun P h => h.elim fun Q h => ⟨P, Q, fun w => h (a w)⟩, fun y => b (W y), fun y => ?_, h3⟩, fun c L => ?_⟩, fun G G' h => ?_⟩
  · show H.symm (cl (W y)) = H.symm (Ψ.symm y)
    rw [h2]; rfl
  · refine Iff.trans ?_ (h4 (H c) L)
    constructor
    · rintro ⟨w, rfl, h⟩; exact ⟨a w, rfl, h⟩
    · rintro ⟨w, h, h'⟩
      exact ⟨b w, H.injective h, h'⟩
  · show Ψ (cl (a G)) = _
    rw [show a G = G' from Subtype.ext h]

theorem noSym_of (g : Real q) (h : NoSym q) : NoSym g.1 := fun σ hσ => h σ (comb_trans (comb_trans g.2.2 hσ) (comb_symm g.2.2))

/-! ## 4. The proofs -/
/-- (2) -/
theorem maps_occur {d : ℕ} (hd : 4 ≤ d) : MapsOccur d := by
  intro J _ I _ r q hr hq n T Ψ hΨ m _ S p hS hne hp N
  choose W hW hWr using fun j => (hΨ j).2
  obtain ⟨V, fV, v, e, Θ, Θ0, a1, a2, a3, ⟨a4, a5, a6⟩, a7, -⟩ := faces_nosym_occur hd J I r q hr hq m S (fun j x => W j (p j x)) hS hne (fun j i a => Reg.comp' (co' := (Subtype.val : T j → n j → ℝ)) (hp j) (hWr j i a)) N
  refine ⟨V, fV, v, e, Θ, fun j c => cl (W j (p j (Θ c))), a1, a2, a7, a3, ⟨a4, a5⟩, fun j => ⟨res_of _ fun w => ⟨_, a6 w j, rfl⟩, fun c => ?_⟩⟩
  show Ψ j (cl (W j (p j (Θ c)))) = _
  rw [hW]; exact (Ψ j).apply_symm_apply _

theorem maps_occur_range (d : ℕ) : MapsOccur d ↔ 4 ≤ d := by
  refine ⟨fun h => ?_, maps_occur⟩
  obtain ⟨V, fV, v, -, Θ, -, -, a, -⟩ := h Empty (fun _ => Empty) (fun _ => 0) (fun j => j.elim) (fun j => j.elim) (fun j => j.elim) (fun _ => Empty) (fun _ => ∅) (fun j => j.elim) (fun j => j.elim) _ _ (fun j => j.elim)
    PT4.Hd.two_basic PT4.Hd.two_ne (fun j => j.elim) 0
  exact (k_occurs_iff d 2 le_rfl).1 ⟨V, fV, v, a, (Nat.card_congr Θ.toEquiv).trans PT4.Hd.two_card⟩

/-- each non-empty basic set is the class space of a polytope without a symmetry, for each d ≥ 4 -/
theorem space {d : ℕ} (hd : 4 ≤ d) {n : Type} [Finite n] {T : Set (n → ℝ)} (hT : Basic T) (h : T.Nonempty) (N : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (q : I → Fin d → ℝ) (Ψ : Cls q ≃ₜ T), N < Fintype.card I ∧ IsPolytope q ∧ NoSym q ∧ Chart Ψ := by
  obtain ⟨V, fV, v, -, Θ, -, a1, a2, -, ⟨a4, a5, -⟩, a7, -⟩ := faces_nosym_occur hd Empty (fun _ => Empty) (fun _ => 0) (fun _ _ _ => 0) (fun j => j.elim) (fun j => j.elim) n T (fun j => j.elim) hT h (fun j => j.elim) N
  exact ⟨V, fV, v, Θ, a1, a2, a7, a4, a5⟩

/-- the classes without names, for polytopes without a symmetry -/
theorem restricts0 {m n : Type} {S : Set (m → ℝ)} {T : Set (n → ℝ)} {p : S → T} {D : ℕ} {q : I → Fin D → ℝ} {v : V → Fin (D + 1) → ℝ} {e : I → V} {Θ : Cls v ≃ₜ S} {Ψ : Cls q ≃ₜ T}
    (h : Restricts p q v e Θ Ψ) (hv : NoSym v) (hq : NoSym q) : Restricts0 p q v e Θ Ψ := by
  obtain ⟨-, -, -, -, -, ρ, h1, h2⟩ := h
  obtain ⟨F, hF⟩ := (NamesFree.of_noSym hv).free0
  obtain ⟨F', hF'⟩ := (NamesFree.of_noSym hq).free0
  refine ⟨F.trans Θ, F'.trans Ψ, fun c => F'.symm (ρ (F c)), fun w => congrArg Θ (hF w), fun w => congrArg Ψ (hF' w), fun w => ⟨(h1 w).1, fun G hG => ?_⟩, fun c => ?_⟩
  · show F'.symm (ρ (F (cl0 w))) = _
    rw [hF, (h1 w).2 G hG, ← hF' G, F'.symm_apply_apply]
  · show Ψ (F' (F'.symm (ρ (F c)))) = p (Θ (F c))
    rw [F'.apply_symm_apply, h2]

/-- (3) -/
theorem any_map {D : ℕ} (hD : 4 ≤ D) : AnyMap D := by
  intro m n _ _ S T hS hne hT p hp N
  have hT' : T.Nonempty := hne.elim fun x hx => ⟨_, (p ⟨x, hx⟩).2⟩
  obtain ⟨I, fI, q, Ψ, b1, b2, b3, b4⟩ := space hD hT hT' N
  obtain ⟨V, fV, v, e, Θ, ρ, c1, c2, c3, -, c5, c6⟩ := maps_occur (show 4 ≤ D + 1 by omega) Unit (fun _ => I) (fun _ => D) (fun _ => q) (fun _ => Nat.lt_succ_self D) (fun _ => b2) (fun _ => n) (fun _ => T) (fun _ => Ψ) (fun _ => b4.1) m S (fun _ => p) hS hne (fun _ => hp) N
  obtain ⟨h1, h2⟩ := c6 ()
  obtain ⟨⟨g, hg⟩, -⟩ := h1 (base c2)
  obtain ⟨Φ, hΦ, hΦ'⟩ := retype g b4
  let b : Real q → Real g.1 := fun w => ⟨w.1, w.2.1, comb_trans (comb_symm g.2.2) w.2.2⟩
  have hb : ∀ G : Real q, Φ (cl (b G)) = Ψ (cl G) := fun G => hΦ' _ _ rfl
  have key : Restricts p g.1 v (e ()) Θ Φ := by
    refine ⟨g.2.1, c2, hg, c5, hΦ, fun c => Φ.symm (p (Θ c)), res_of _ fun w => ?_, fun c => Φ.apply_symm_apply _⟩
    obtain ⟨⟨G, hG⟩, a⟩ := h1 w
    refine ⟨b G, hG, ?_⟩
    rw [Homeomorph.symm_apply_eq, hb, ← a G hG, h2]
  exact ⟨I, V, fI, fV, g.1, v, e (), Θ, Φ, b1, c1, key, c3, noSym_of g b3, restricts0 key c3 (noSym_of g b3)⟩

/-- (4) -/
theorem any_map_range (D : ℕ) : AnyMap D ↔ 5 ≤ D + 1 := by
  refine ⟨fun h => ?_, fun h => any_map (by omega)⟩
  obtain ⟨I, -, fI, -, q, -, -, -, Ψ, -, -, ⟨b1, -⟩, -⟩ := h _ _ _ _ PT4.Hd.two_basic PT4.Hd.two_ne PT4.Hd.two_basic id (fun k => PT4.G.reg_coord _ k) 0
  have := (k_occurs_iff D 2 le_rfl).1 ⟨I, fI, q, b1, (Nat.card_congr Ψ.toEquiv).trans PT4.Hd.two_card⟩
  omega

/-- a restriction map to a facet is regular -/
theorem Restricts.reg {m n : Type} {S : Set (m → ℝ)} {T : Set (n → ℝ)} {p : S → T} {D : ℕ} [Finite V] {q : I → Fin D → ℝ} {v : V → Fin (D + 1) → ℝ} {e : I → V} {Θ : Cls v ≃ₜ S} {Ψ : Cls q ≃ₜ T}
    (h : Restricts p q v e Θ Ψ) : RegMap p := by
  obtain ⟨h1, h2, -, h3, h4, ρ, h5, h6⟩ := h
  have := res_regular _ _ _ _ q v e h1 h2 _ _ S T Θ Ψ h3.1 h4.1 ρ h5
  simpa only [h6, Θ.apply_symm_apply] using this

/-- (4) -/
theorem exact {D : ℕ} (hD : 4 ≤ D) : Exact D := by
  intro m n _ _ S T hS hne hT p
  refine ⟨fun ⟨I, V, _, _, q, v, e, Θ, Ψ, h⟩ => h.reg, fun h => ?_⟩
  obtain ⟨I, V, fI, fV, q, v, e, Θ, Ψ, -, -, a, -⟩ := any_map hD m n S T hS hne hT p h 0
  exact ⟨I, V, .of_fintype I, .of_fintype V, q, v, e, Θ, Ψ, a⟩

/-- the polytope at one node -/
structure Floor (D N : ℕ) {n : Type} (S : Set (n → ℝ)) where
  I : Type
  fin : Fintype I
  q : I → Fin D → ℝ
  Θ : Cls q ≃ₜ S
  card : N < Fintype.card I
  poly : IsPolytope q
  nosym : NoSym q
  chart : Chart Θ

theorem floor {D : ℕ} (hD : 4 ≤ D) (N : ℕ) {n : Type} [Finite n] {S : Set (n → ℝ)} (hS : Basic S) (h : S.Nonempty) : Nonempty (Floor D N S) := by
  obtain ⟨I, fI, q, Ψ, a, b, c, d⟩ := space hD hS h N
  exact ⟨⟨I, fI, q, Ψ, a, b, c, d⟩⟩

/-- (7) -/
theorem diagrams {D : ℕ} (hD : 4 ≤ D) : Diagrams D := by
  intro A n _ S K _ s p hS hne hp N
  have step : ∀ i (f : ∀ a, Floor (D + i) N (S i a)) (b : A (i + 1)), ∃ (f' : Floor (D + (i + 1)) N (S (i + 1) b)) (e : ∀ k, (f (s i b k)).I → f'.I) (ρ : ∀ k, Cls f'.q → Cls (f (s i b k)).q),
      Apart e ∧ ∀ k, IsRes (f (s i b k)).q f'.q (e k) (ρ k) ∧ ∀ c, (f (s i b k)).Θ (ρ k c) = p i b k (f'.Θ c) := fun i f b => by
    have := fun a => (f a).fin
    obtain ⟨V, fV, v, e, Θ, ρ, c1, c2, c3, c4, c5, c6⟩ := maps_occur (d := D + (i + 1)) (by omega) (K i b) (fun k => (f (s i b k)).I) (fun _ => D + i) (fun k => (f (s i b k)).q) (fun _ => by omega) (fun k => (f _).poly)
      (fun k => n i (s i b k)) (fun k => S i (s i b k)) (fun k => (f _).Θ) (fun k => (f _).chart.1) (n (i + 1) b) (S (i + 1) b) (p i b) (hS _ _) (hne _ _) (hp i b) N
    exact ⟨⟨V, fV, v, Θ, c1, c2, c3, c5⟩, e, ρ, c4, c6⟩
  choose f' e ρ h h' using step
  let f : ∀ i a, Floor (D + i) N (S i a) := fun i => Nat.rec (fun a => (floor hD N (hS 0 a) (hne 0 a)).some) (fun i f => f' i f) i
  exact ⟨fun i a => (f i a).I, fun i a => (f i a).fin, fun i a => (f i a).q, fun i => e i (f i), fun i a => (f i a).Θ, fun i => ρ i (f i), fun i a => ⟨(f i a).card, (f i a).poly, (f i a).nosym, (f i a).chart⟩, fun i => h i (f i), fun i => h' i (f i)⟩

/-- (6) for D follows from (7) for D -/
theorem Diagrams.tower {D : ℕ} (h : Diagrams D) : Tower D := by
  intro n _ S p hS hne hp N
  obtain ⟨I, fI, q, e, Θ, ρ, h1, -, h2⟩ := h (fun _ => Unit) (fun i _ => n i) (fun i _ => S i) (fun _ _ => Unit) (fun _ _ _ => ()) (fun i _ _ => p i) (fun i _ => hS i) (fun i _ => hne i) (fun i _ _ => hp i) N
  exact ⟨fun i => I i (), fun i => fI i (), fun i => q i (), fun i => e i () (), fun i => Θ i (), fun i => ρ i () (), fun i => ⟨(h1 i ()).1, (h1 i ()).2.1, (h1 i ()).2.2.1, (h1 i ()).2.2.2, h2 i () ()⟩⟩

theorem Tower.low {D : ℕ} (h : Tower D) : 4 ≤ D := by
  obtain ⟨I, fI, q, _, Θ, _, h⟩ := h _ (fun _ => PT4.Hd.Two) (fun _ => id) (fun _ => PT4.Hd.two_basic) (fun _ => PT4.Hd.two_ne) (fun _ k => PT4.G.reg_coord _ k) 0
  exact (k_occurs_iff D 2 le_rfl).1 ⟨I 0, fI 0, q 0, (h 0).2.1, (Nat.card_congr (Θ 0).toEquiv).trans PT4.Hd.two_card⟩

end

/-- THE THEOREM -/
theorem every_map : EveryMap := ⟨res_exists, maps_occur_range, any_map_range, fun _ h => exact (by omega), res_regular, fun _ => ⟨Tower.low, fun h => (diagrams h).tower⟩, fun _ => ⟨fun h => h.tower.low, diagrams⟩⟩

end PT4.Mp
