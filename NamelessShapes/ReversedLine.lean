/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.ReflectionsCompact
public import Library.Polytopes.TwoMirrors
public import Library.Universal.Normal

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

A line of shapes that a mirror reverses (Theorem 8.13 and Corollary 8.14)

=== HAND PROOF
**The printed proof.** Let the affine reflection T take the vertex set of w onto itself, and let s be its automorphism. Choose coordinates with T(x,t) = (x,-t). For λ > 0 let w^λ be w with the negative heights multiplied by λ, and let c(t) = [w^(e^t)]. The map (x,t) ↦ (x,-t/λ) takes the vertex u of w^λ to the vertex s(u) of w^(1/λ).
So s c(t) = c(-t). If neither (i) nor (ii) holds, there are at least two vertices above the mirror and at least two plus facets. Then a continuous ratio of values of facet forms is strictly monotone along c, so c is injective, and another one (or the same) tends to 0 or to infinity at both ends, so c is proper.
An injective proper continuous map into the locally compact Hausdorff space M(P) is a homeomorphism onto a closed subset.

**The proof in this file** gives more, one closed embedding F of Fix(s) × ℝ into M(P) with F(k,0) = k and s F(k,t) = F(k,-t) (`PT4.Fl.nTop`), and takes the line of [w]. It has three parts.

First part, matrices (`section mat`). Rows i, columns j, a relation inc (the places of the zeros), involutions s of the rows and u of the columns that keep inc. Different rows (columns) are separated by the zeros. N is a matrix with this pattern, positive off it,
with N(si,uj) = N(i,j). Put A = (N(i,j) + N(si,j))/2, D = (N(i,j) - N(si,j))/2. So A ≥ |D|. THE FLOW: fl t N = A + min(D,0) + θ max(D,0), θ = exp(t sg D(i,j0)), j0 a fixed column with u j0 ≠ j0.
(1) Three different rows of a matrix with the pattern are independent. [Let p r1 + q r2 + r r3 = 0, p > 0. If r ≥ 0 look at a column with a zero in r2 and none in r1; if q ≥ 0 the same with r3; if q, r < 0 at a column with a zero in r1 and none in r2.]
(2) N ≤ K fl t N and fl t N ≤ K N, K = 1 + exp|t|. So fl t N has the pattern.
(3) Let D(i,j) = ξ_i ε_j with ε_j0 < 0, l = exp t. Then fl t N = A + ξ'_i ε'_j, where ξ' = ξ for ξ ≥ 0 and l ξ for ξ < 0, ε' = ε for ε ≤ 0 and ε/l for ε > 0. A does not change under s and under u, ξ and ε change the sign. So
 row i - row si = (1+l) ξ_i ε', and column j - column uj = (1+1/l) ε_j ξ'.
(4) Let M(i,j) = c_i r_j (fl t N)(i,j). By (3) the four rows i, si, i1, si1 of M have a relation with the coefficients 1/c_i and -1/c_si at the rows i, si. By (1) the quotient c_i/c_si is determined by M; and if M runs along an ultrafilter to a matrix with the
 pattern, then c_i/c_si has a limit > 0: scale the four coefficients so that the sum of the absolute values is 1; they have limits; if the limit of one of the first two is 0, all are 0 by (1). The same for the columns.
(5) Let i0 have a zero at j0, and si0 none. Then M(si0,j0)/M(i0,uj0) = l (c_si0/c_i0)(r_j0/r_uj0). So l is determined by M, and has a limit > 0 in the situation of (4).
(6) N ↦ fl t N is injective: G = fl(i,j) - fl(si,j) has the sign of D(i,j) and is (1+θ) D or (1+1/θ) D.

Second part, slack matrices (`section slack`). MM = the matrices M (vertex, facet) with the zero pattern of v, positive off it, of rank ≤ d+1.
(1) There is a continuous map C : MM → M(v), C(M) = the class of w exactly if M is a slack matrix of w; and a continuous m : M(v) → MM with C(m(k)) = k. [C = scale to the normal form, then the homeomorphism `classes` of `Library/Restrict/Main.lean`. m = the normal form.]
(2) C(M) = C(M') exactly if M'(i,Z) = c_i r_Z M(i,Z) with c, r > 0. [Forms that are 0 on a facet are proportional.]
(3) An involution s of the names acts on the facets, Z ↦ uZ = sZ, and s C(M) = C(M(s·,u·)).
(4) Let s C(M) = C(M). By (2), (3) M(si,uZ) = c_i r_Z M(i,Z). So n(i,Z) = (M(i,Z) M(si,uZ))^(1/2) = (c_i)^(1/2) (r_Z)^(1/2) M(i,Z) is in MM, C(n) = C(M), and n(si,uZ) = n(i,Z). It is continuous in M. So there is a continuous
 choice n of a SYMMETRIC slack matrix for the fixed classes, without any choice of a projective map.
(5) Let w be a realization with a mirror for s. Then there are r ≥ d vertices j_k and facets z_k with: j_l and s j_l are on z_k for l < k; not both j_k and s j_k are on z_k. [The vectors p_i = (1,w_i) + (1,w_si) and (0,n) span ℝ^(d+1), so the p_i have rank ≥ d.
 If a form f is ≥ 0 on the p_i, then f + f∘T is ≥ 0 on the vertices, T the reflection, and it has the same zeros; so each face of the vectors p_i is a face G of w with sG = G, and it is separated from the other vertices by facets. Take a flag.]
(6) This is a statement on names and facets only, so it holds for EACH symmetric matrix N of MM: the rows A_i = (N_i + N_si)/2 have rank ≥ d (triangular table), they are kept by u, the rows D_i = (N_i - N_si)/2 change the sign. So the spans of the A_i and of the D_i
 meet in 0 and are in the row space of N of dimension ≤ d+1. So the D_i have rank ≤ 1. [This says that s is a mirror in EVERY fixed class; the proof uses no realization of that class.]
(7) The moved matrix fl t N = A + ξ'ε' (the first part) is in MM: its rows are in span(A_i) + ℝ ε', and dim span(A_i) + 1 ≤ dim row space of N, because the row space contains ε, which is not kept by u.

Third part, the closed embedding (`nTop`). Notation of the first part and the second part: C : MM → M(v), m, n (the symmetric slack matrix of a fixed class), u the action on the facets.
(1) NoExc gives two vertices a, b above the mirror; a, sa, b, sb are different. It gives two plus facets Z0, Z1; Z0, uZ0, Z1, uZ1 are different, since uZ0 has a vertex below the mirror. So for each vertex i (facet Z) some vertex i1 (facet) with s i1 ≠ i1 is not in {i, si}.
 There is i0 on Z0 with s i0 not on Z0, because Z0 is not in uZ0.
(2) F(k,t) = C(fl t (n k)). It is in M(v) by (7) of the second part, F(k,0) = C(n k) = k, s F(k,t) = F(k,-t) by the symmetry of n k. It is continuous: for si = i the rows are constant in t; for si ≠ i the number D(i,Z0) is not 0, so its sign is locally constant.
(3) F is injective. Let F(k,t) = F(k',t'): fl t' (n k') = c r fl t (n k). By (4) of the first part c_i = c_si for all i with si ≠ i, and r_Z0 = r_uZ0. By (5) exp t' = exp t. So fl t (n k') = c r fl t (n k) = fl t (c r (n k)), and by (6) n k' = c r (n k): k' = k.
(4) F is proper. Let (k,t) run along an ultrafilter with F(k,t) → x. Then the normal forms m(F(k,t)) = c r fl t (n k) → m(x), which has the pattern. By (4), (5) of the first part exp t has a limit > 0, so t → t1. By (2) of the first part the entries of
 m(F(k,t)) and of c r (n k) have quotients between 1/K and K for a constant K. So c r (n k) has a limit with the pattern, it is in MM, because rank ≤ d+1 is a closed condition, and k = C(c r (n k)) has a limit k1. Fix is closed, because M(v) is a Hausdorff space. So (k,t) → (k1,t1).
(5) A proper injective continuous map is a closed embedding.

**The exceptions** (`one_or_facet`, `ends_of`). Let there be two vertices above the mirror and only one plus facet A. Each vertex above the mirror is on a plus facet, so it is on A. Let b be a vertex in the mirror that is not on A. Then b = s(b) is not on s(A), the only minus facet. So the forms of all facets through b
do not depend on t, and these facets have a line in common. This is impossible for a vertex. So A is the set of all vertices with t ≥ 0, and as in Theorem 8.1 the exception (i) follows. If there is one vertex above the mirror, (ii) follows as there.

=== FIDELITY
* `reversed_line`: the words polytope, realization, class, shape space with names, automorphism, affine reflection and facet are those of `Challenge.lean`. `IsRenamed s x x'` says that x' = s x, so the last clause is "s c(t) = c(-t)". "A homeomorphism from ℝ onto a closed subset of M(P)" is `Topology.IsClosedEmbedding`. `IsExchange v s` is
"(i) or (ii) of Theorem 8.1". The automorphism s of T is the only permutation with T(w_a) = w_(s a). SAME as Theorem 8.13. `d ≥ 1` is no hypothesis: it follows, because there is an affine reflection.
* `reversed_line_equivariant`: `IsEquivariant ρ v s Θ W` is the conclusion of Theorem D with (i) and (ii); the condition (1.1) is not a hypothesis. It says a little more than Corollary 8.14: S is any topological space, G need not be finite, and ρ need not be injective.
* No cited theorem is a hypothesis.
* Two limits of the theorem. It is false without the exceptions: the shape space of a triangle is one point. The clause cannot say `s c(t) = c(t)`: for the 3-polytope with the vertices x = (-1,0,0), y = (1,0,0), a = (0,1,1/2), b = (0,0,1) and s(a), s(b), where the mirror changes the sign of the last coordinate,
the plus facets are xab and yab, so (i) and (ii) do not hold, and s fixes only one class. (With a vector relation s(a) - a = αx + βy + γb, where x + y = b + s(b), a class that s fixes has α = β = -γ/2.)
* Fidelity. A separate AI reader compared each Lean statement, without its name, its comments and its proof, with the printed text; the words SAME and STRONGER are the result. `reversed_line` and `reversed_line_equivariant` SAME as Theorem 8.13 and Corollary 8.14; the more general hypotheses named above do not change the conclusions.

=== STATEMENTS
`reversed_line` `reversed_line_equivariant`
-/

open Module Filter Topology

namespace PT4.Fl

open PU6 (IsPolytope IsFace IsCombIso IsProjIso)
open PT4Fin (Eh hom)
open PT4.G (Real Cls cl)
open PT4.MirC (Mirror)
open PT4.W10 (act ren)

section defs

open PT4Fin (IsFacet)

/-- the action on the classes, on the class of a realization -/
theorem act_cl {V : Type} {d : ℕ} {v : V → Fin d → ℝ} {s : V ≃ V} (hs : IsCombIso v v s) (w : Real v) : act hs (cl w) = cl (ren hs w) := rfl

/-- a plus facet: a facet with all vertices at height ≥ 0 and one at height > 0 -/
def PlusFacet {V : Type} {d : ℕ} (w : V → Fin d → ℝ) (h : Dual ℝ (Eh d)) (Z : Set V) : Prop :=
  IsFacet w Z ∧ (∀ i ∈ Z, 0 ≤ h (1, w i)) ∧ ∃ i ∈ Z, 0 < h (1, w i)

/-- the mirror h = 0 is no exception: at least two vertices are above it, and there are at least two plus facets -/
def NoExc {V : Type} {d : ℕ} (w : V → Fin d → ℝ) (h : Dual ℝ (Eh d)) : Prop :=
  (∃ i j, i ≠ j ∧ 0 < h (1, w i) ∧ 0 < h (1, w j)) ∧ ∃ Z Z', Z ≠ Z' ∧ PlusFacet w h Z ∧ PlusFacet w h Z'

/-- the classes that s fixes -/
def Fix {V : Type} {d : ℕ} {v : V → Fin d → ℝ} {s : V ≃ V} (hs : IsCombIso v v s) : Set (Cls v) := {k | act hs k = k}

/-- An involution of the names acts on the classes as an involution. Hand proof: the names are changed twice by `s`. -/
theorem act_act {V : Type} {d : ℕ} {v : V → Fin d → ℝ} {s : V ≃ V} (hs : IsCombIso v v s) (h2 : ∀ i, s (s i) = i) (k : Cls v) : act hs (act hs k) = k := by
  obtain ⟨w, rfl⟩ := PT4.G.cl_surj k
  rw [act_cl, act_cl]
  exact congrArg cl (Subtype.ext (funext fun i => congrArg w.1 (h2 i)))

/-- a mirror induces an involution of the names -/
theorem mirror_invol {V : Type} {d : ℕ} {w : V → Fin d → ℝ} (hw : IsPolytope w) {s : V ≃ V} {h : Dual ℝ (Eh d)} {n : Fin d → ℝ} (M : Mirror w s h n) (i : V) : s (s i) = i := by
  apply hw.2.injective
  rw [M.map, M.ht, M.map]
  module

/-- The same for the automorphism of a mirror. -/
theorem act_invol {V : Type} {d : ℕ} {v : V → Fin d → ℝ} {s : V ≃ V} (hs : IsCombIso v v s) (w : Real v) {h : Dual ℝ (Eh d)} {n : Fin d → ℝ} (M : Mirror w.1 s h n) (k : Cls v) :
    act hs (act hs k) = k := act_act hs (mirror_invol w.2.1 M) k

/-- The statement of the closed embedding of `Fix(s) × ℝ`, every dimension `d`. -/
def NTop : Prop :=
  ∀ (V : Type) [Finite V] (d : ℕ) (v : V → Fin d → ℝ) (s : V ≃ V) (hs : IsCombIso v v s) (w : Real v) (h : Dual ℝ (Eh d)) (n : Fin d → ℝ), IsPolytope v → Mirror w.1 s h n → NoExc w.1 h →
    ∃ F : Fix hs × ℝ → Cls v, Topology.IsClosedEmbedding F ∧ (∀ k, F (k, 0) = k.1) ∧ ∀ k t, act hs (F (k, t)) = F (k, -t)

end defs

section mat

variable {I J : Type}

/-- the zero pattern: 0 at the incidences, positive elsewhere -/
structure PP (inc : I → J → Prop) (M : I → J → ℝ) : Prop where
  zero : ∀ i j, inc i j → M i j = 0
  pos : ∀ i j, ¬ inc i j → 0 < M i j

/-- A matrix with the pattern has no negative entry. Hand proof: it is 0 on the pattern and positive off it. -/
theorem PP.nn {inc : I → J → Prop} {M : I → J → ℝ} (h : PP inc M) (i : I) (j : J) : 0 ≤ M i j := by
  by_cases q : inc i j; exacts [(h.zero i j q).ge, (h.pos i j q).le]

/-- different rows are separated by the zeros -/
def Sep (inc : I → J → Prop) : Prop := ∀ i i', i ≠ i' → ∃ j, inc i j ∧ ¬ inc i' j

/-- (1) three different rows are independent -/
theorem indep3 {inc : I → J → Prop} (hS : Sep inc) {M : I → J → ℝ} (h : PP inc M) {i j k : I} (hij : i ≠ j) (hik : i ≠ k) {p q r : ℝ}
    (e : ∀ c, p * M i c + q * M j c + r * M k c = 0) : p = 0 := by
  have key : ∀ p q r : ℝ, 0 < p → ¬ ∀ c, p * M i c + q * M j c + r * M k c = 0 := fun p q r hp e => by
    rcases le_or_gt 0 r with hr | hr
    · obtain ⟨c, c1, c2⟩ := hS j i hij.symm
      have := e c
      rw [h.zero j c c1] at this
      nlinarith [mul_pos hp (h.pos i c c2), mul_nonneg hr (h.nn k c)]
    · rcases le_or_gt 0 q with hq | hq
      · obtain ⟨c, c1, c2⟩ := hS k i hik.symm
        have := e c
        rw [h.zero k c c1] at this
        nlinarith [mul_pos hp (h.pos i c c2), mul_nonneg hq (h.nn j c)]
      · obtain ⟨c, c1, c2⟩ := hS i j hij
        have := e c
        rw [h.zero i c c1] at this
        nlinarith [mul_neg_of_neg_of_pos hq (h.pos j c c2), mul_nonpos_of_nonpos_of_nonneg hr.le (h.nn k c)]
  rcases lt_trichotomy p 0 with hp | hp | hp
  · exact absurd (fun c => by linarith [e c]) (key (-p) (-q) (-r) (by linarith))
  · exact hp
  · exact absurd e (key p q r hp)

/-! ## The flow -/

/-- half of the difference of the rows i and si -/
noncomputable def dl (s : I → I) (N : I → J → ℝ) (i : I) (j : J) : ℝ := (N i j - N (s i) j) / 2

/-- the sign -/
noncomputable def sg (x : ℝ) : ℝ := x / |x|

/-- The sign of a positive number is 1. -/
theorem sg_pos {x : ℝ} (h : 0 < x) : sg x = 1 := by rw [sg, abs_of_pos h, div_self h.ne']
/-- The sign of a negative number is -1. -/
theorem sg_neg {x : ℝ} (h : x < 0) : sg x = -1 := by rw [sg, abs_of_neg h, div_neg, div_self h.ne]
/-- The sign is odd. -/
theorem sg_symm (x : ℝ) : sg (-x) = - sg x := by simp [sg, neg_div]
/-- A positive factor does not change the sign. -/
theorem sg_mul {c : ℝ} (hc : 0 < c) (x : ℝ) : sg (c * x) = sg x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [sg_neg h, sg_neg (mul_neg_of_pos_of_neg hc h)]
  · simp
  · rw [sg_pos h, sg_pos (mul_pos hc h)]
/-- The sign has the absolute value 0 or 1. -/
theorem sg_abs (x : ℝ) : |sg x| ≤ 1 := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [sg_neg h]; norm_num
  · rw [show sg 0 = 0 from zero_div _]; norm_num
  · rw [sg_pos h]; norm_num

/-- the factor in the row i -/
noncomputable def th (s : I → I) (j0 : J) (t : ℝ) (N : I → J → ℝ) (i : I) : ℝ := Real.exp (t * sg (dl s N i j0))

/-- THE FLOW -/
noncomputable def fl (s : I → I) (j0 : J) (t : ℝ) (N : I → J → ℝ) (i : I) (j : J) : ℝ :=
  (N i j + N (s i) j) / 2 + min (dl s N i j) 0 + max (dl s N i j) 0 * th s j0 t N i

/-- The flow does not move an entry with `D ≤ 0`. Hand proof: the definition. -/
theorem fl_neg {s : I → I} {j0 : J} {t : ℝ} {N : I → J → ℝ} {i : I} {j : J} (h : dl s N i j ≤ 0) : fl s j0 t N i j = N i j := by
  rw [fl, min_eq_left h, max_eq_right h, dl]; ring
/-- The flow multiplies the difference by `θ` if `D ≥ 0`. Hand proof: the definition. -/
theorem fl_pos {s : I → I} {j0 : J} {t : ℝ} {N : I → J → ℝ} {i : I} {j : J} (h : 0 ≤ dl s N i j) :
    fl s j0 t N i j = (N i j + N (s i) j) / 2 + dl s N i j * th s j0 t N i := by
  rw [fl, min_eq_right h, max_eq_left h]; ring

/-- At the time 0 the flow is the identity. -/
theorem fl_zero (s : I → I) (j0 : J) (N : I → J → ℝ) : fl s j0 0 N = N := by
  funext i j
  rcases le_total (dl s N i j) 0 with h | h
  · exact fl_neg h
  · rw [fl_pos h, th, zero_mul, Real.exp_zero, dl]; ring

/-- `θ` is positive. -/
theorem th_pos (s : I → I) (j0 : J) (t : ℝ) (N : I → J → ℝ) (i : I) : 0 < th s j0 t N i := Real.exp_pos _

/-- `θ` and its inverse are at most `exp |t|`. Hand proof: the sign has absolute value at most 1. -/
theorem th_le (s : I → I) (j0 : J) (t : ℝ) (N : I → J → ℝ) (i : I) : th s j0 t N i ≤ Real.exp |t| ∧ (th s j0 t N i)⁻¹ ≤ Real.exp |t| := by
  have h : |t * sg (dl s N i j0)| ≤ |t| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (sg_abs _)
  have := abs_le.1 h
  unfold th
  rw [← Real.exp_neg]
  exact ⟨Real.exp_le_exp.2 this.2, Real.exp_le_exp.2 (by linarith [this.1])⟩

/-- (2) -/
theorem fl_bound {inc : I → J → Prop} {N : I → J → ℝ} (h : PP inc N) (s : I → I) (j0 : J) (t : ℝ) (i : I) (j : J) :
    N i j ≤ (1 + Real.exp |t|) * fl s j0 t N i j ∧ fl s j0 t N i j ≤ (1 + Real.exp |t|) * N i j := by
  have n1 := h.nn i j
  have n2 := h.nn (s i) j
  have K := Real.exp_pos |t|
  rcases le_or_gt (dl s N i j) 0 with q | q
  · rw [fl_neg q]; constructor <;> nlinarith
  · rw [fl_pos q.le]
    obtain ⟨t1, t2⟩ := th_le s j0 t N i
    have t0 := th_pos s j0 t N i
    set θ := th s j0 t N i
    have eN : N i j = (N i j + N (s i) j) / 2 + dl s N i j := by rw [dl]; ring
    set D := dl s N i j
    set A := (N i j + N (s i) j) / 2 with hA
    have A0 : 0 ≤ A := by positivity
    rw [eN]
    have t3 : 1 ≤ Real.exp |t| * θ := by
      have := mul_le_mul_of_nonneg_right t2 t0.le
      rwa [inv_mul_cancel₀ t0.ne'] at this
    constructor
    · nlinarith [mul_nonneg A0 K.le, mul_pos q t0, mul_le_mul_of_nonneg_left t3 q.le]
    · nlinarith [mul_nonneg A0 K.le, mul_le_mul_of_nonneg_left t1 q.le]

/-- (2) of the first part: the flow keeps the pattern. -/
theorem fl_pat {inc : I → J → Prop} {N : I → J → ℝ} (h : PP inc N) (s : I → I) (j0 : J) (t : ℝ) : PP inc (fl s j0 t N) := by
  have K : 0 < 1 + Real.exp |t| := by positivity
  refine ⟨fun i j q => ?_, fun i j q => ?_⟩ <;> obtain ⟨b1, b2⟩ := fl_bound h s j0 t i j
  · rw [h.zero i j q] at b1 b2
    exact le_antisymm (by simpa using b2) ((mul_nonneg_iff_of_pos_left K).1 b1)
  · exact (mul_pos_iff_of_pos_left K).1 ((h.pos i j q).trans_le b1)

/-- factors of the rows that are equal on i and si, and any factors of the columns -/
theorem fl_scale {s : I → I} (j0 : J) (t : ℝ) (N : I → J → ℝ) {c : I → ℝ} {r : J → ℝ} (hc : ∀ i, 0 < c i) (hr : ∀ j, 0 < r j) (cs : ∀ i, c (s i) = c i) (i : I) (j : J) :
    fl s j0 t (fun i j => c i * r j * N i j) i j = c i * r j * fl s j0 t N i j := by
  have p : 0 < c i * r j := mul_pos (hc i) (hr j)
  have e : ∀ j, dl s (fun i j => c i * r j * N i j) i j = c i * r j * dl s N i j := fun j => by simp only [dl, cs]; ring
  have et : th s j0 t (fun i j => c i * r j * N i j) i = th s j0 t N i := by rw [th, th, e, sg_mul (mul_pos (hc i) (hr j0))]
  rcases le_total (dl s N i j) 0 with h | h
  · rw [fl_neg h, fl_neg (by rw [e]; exact mul_nonpos_of_nonneg_of_nonpos p.le h)]
  · rw [fl_pos h, fl_pos (by rw [e]; exact mul_nonneg p.le h), et, e, cs]; ring

section invol
variable {s : I → I} (s2 : ∀ i, s (s i) = i)
include s2

/-- `D` changes its sign under `s`. -/
theorem dl_s (N : I → J → ℝ) (i : I) (j : J) : dl s N (s i) j = - dl s N i j := by rw [dl, dl, s2]; ring

/-- `θ` goes to its inverse under `s`. -/
theorem th_s (j0 : J) (t : ℝ) (N : I → J → ℝ) (i : I) : th s j0 t N (s i) = (th s j0 t N i)⁻¹ := by
  rw [th, th, dl_s s2, sg_symm, mul_neg, Real.exp_neg]

/-- (6): the difference of the rows i and si of the moved matrix -/
theorem fl_diff (j0 : J) (t : ℝ) (N : I → J → ℝ) (i : I) (j : J) :
    fl s j0 t N i j - fl s j0 t N (s i) j = if 0 ≤ dl s N i j then (1 + th s j0 t N i) * dl s N i j else (1 + (th s j0 t N i)⁻¹) * dl s N i j := by
  split_ifs with h
  · rw [fl_pos h, fl_neg (by rw [dl_s s2]; linarith), dl]; ring
  · have h' := (not_le.1 h).le
    rw [fl_neg h', fl_pos (by rw [dl_s s2]; linarith), dl_s s2, th_s s2, s2, dl]; ring

/-- The flow keeps the sign of the difference of two rows `i` and `s i`. Hand proof: the difference is multiplied by a positive number. -/
theorem sg_diff (j0 : J) (t : ℝ) (N : I → J → ℝ) (i : I) (j : J) : sg (fl s j0 t N i j - fl s j0 t N (s i) j) = sg (dl s N i j) := by
  rw [fl_diff s2]
  have := th_pos s j0 t N i
  split_ifs
  · exact sg_mul (by positivity) _
  · exact sg_mul (by positivity) _

/-- (6): the flow is injective for each t -/
theorem fl_inj (j0 : J) (t : ℝ) {N N' : I → J → ℝ} (h : fl s j0 t N = fl s j0 t N') : N = N' := by
  have g : ∀ i j, sg (dl s N i j) = sg (dl s N' i j) := fun i j => by rw [← sg_diff s2 j0 t N, ← sg_diff s2 j0 t N', h]
  have t1 : ∀ i, th s j0 t N i = th s j0 t N' i := fun i => by rw [th, th, g]
  have D : ∀ i j, dl s N i j = dl s N' i j := fun i j => by
    have e : fl s j0 t N i j - fl s j0 t N (s i) j = fl s j0 t N' i j - fl s j0 t N' (s i) j := by rw [h]
    rw [fl_diff s2, fl_diff s2, t1] at e
    have p := th_pos s j0 t N' i
    have p1 : 1 + th s j0 t N' i ≠ 0 := by positivity
    have p2 : 1 + (th s j0 t N' i)⁻¹ ≠ 0 := by positivity
    have q := g i j
    by_cases a : 0 ≤ dl s N i j <;> by_cases b : 0 ≤ dl s N' i j
    · rw [ite_eq_left a, ite_eq_left b] at e; exact mul_left_cancel₀ p1 e
    · rw [sg_neg (not_le.1 b)] at q
      rcases a.eq_or_lt with a | a
      · rw [← a, show sg 0 = 0 from zero_div _] at q; norm_num at q
      · rw [sg_pos a] at q; norm_num at q
    · rw [sg_neg (not_le.1 a)] at q
      rcases b.eq_or_lt with b | b
      · rw [← b, show sg 0 = 0 from zero_div _] at q; norm_num at q
      · rw [sg_pos b] at q; norm_num at q
    · rw [ite_eq_right a, ite_eq_right b] at e; exact mul_left_cancel₀ p2 e
  funext i j
  have e := congrFun (congrFun h i) j
  rw [fl, fl, t1, D] at e
  have := D i j
  rw [dl, dl] at this
  linarith

/-- the flow and the involutions -/
theorem fl_act {u : J → J} {j0 : J} {N : I → J → ℝ} (hN : ∀ i j, N (s i) (u j) = N i j) (t : ℝ) (i : I) (j : J) : fl s j0 t N (s i) (u j) = fl s j0 (-t) N i j := by
  have e : dl s N (s i) (u j) = dl s N i j := by
    have := hN (s i) j
    rw [dl, dl, hN, this]
  have et : th s j0 t N (s i) = th s j0 (-t) N i := by rw [th, th, dl_s s2, sg_symm]; ring_nf
  rw [fl, fl, e, et, hN, hN (s i) j]
end invol

/-! ## The system: two involutions, and a symmetric matrix with a difference of rank one -/

/-- the data that do not depend on the matrix -/
structure Sys (inc : I → J → Prop) (s : I → I) (u : J → J) (j0 : J) : Prop where
  s2 : ∀ i, s (s i) = i
  u2 : ∀ j, u (u j) = j
  cov : ∀ i j, inc (s i) (u j) ↔ inc i j
  sepI : Sep inc
  sepJ : Sep fun j i => inc i j
  mv : u j0 ≠ j0

/-- a symmetric matrix with the pattern; the difference of the rows i, si has rank one -/
structure Sy (inc : I → J → Prop) (s : I → I) (u : J → J) (N : I → J → ℝ) : Prop where
  pat : PP inc N
  sym : ∀ i j, N (s i) (u j) = N i j
  one : ∃ (ξ : I → ℝ) (ε : J → ℝ), ∀ i j, dl s N i j = ξ i * ε j

variable {inc : I → J → Prop} {s : I → I} {u : J → J} {j0 : J} {N : I → J → ℝ}

/-- The symmetry, solved for the column. -/
theorem Sy.sym' (S : Sys inc s u j0) (h : Sy inc s u N) (i : I) (j : J) : N i (u j) = N (s i) j := by have := h.sym (s i) j; rwa [S.s2] at this

/-- (3): the two factors with their signs -/
theorem Sy.coords (S : Sys inc s u j0) (h : Sy inc s u N) :
    ∃ (ξ : I → ℝ) (ε : J → ℝ), (∀ i j, dl s N i j = ξ i * ε j) ∧ ε j0 < 0 ∧ (∀ i, ξ (s i) = - ξ i) ∧ (∀ j, ε (u j) = - ε j) ∧ (∀ i, s i ≠ i → ξ i ≠ 0) ∧ ∀ j, u j ≠ j → ε j ≠ 0 := by
  have mi : ∀ i, s i ≠ i → ∃ j, dl s N i j ≠ 0 := fun i hi => by
    obtain ⟨j, j1, j2⟩ := S.sepI i (s i) hi.symm
    refine ⟨j, ?_⟩
    rw [dl, h.pat.zero i j j1]
    have := h.pat.pos _ _ j2
    intro q; linarith
  have mj : ∀ j, u j ≠ j → ∃ i, dl s N i j ≠ 0 := fun j hj => by
    obtain ⟨i, i1, i2⟩ := S.sepJ j (u j) hj.symm
    refine ⟨i, ?_⟩
    have := h.pat.pos _ _ i2
    rw [h.sym' S] at this
    rw [dl, h.pat.zero i j i1]
    intro q; linarith
  have fin : ∀ (ξ : I → ℝ) (ε : J → ℝ), (∀ i j, dl s N i j = ξ i * ε j) → ε j0 < 0 →
      (∀ i, ξ (s i) = - ξ i) ∧ (∀ j, ε (u j) = - ε j) ∧ (∀ i, s i ≠ i → ξ i ≠ 0) ∧ ∀ j, u j ≠ j → ε j ≠ 0 := fun ξ ε e e0 => by
    obtain ⟨i0, hi0⟩ := mj j0 S.mv
    have x0 : ξ i0 ≠ 0 := fun q => hi0 (by rw [e, q, zero_mul])
    refine ⟨fun i => mul_right_cancel₀ e0.ne ?_, fun j => mul_left_cancel₀ x0 ?_, fun i hi q => ?_, fun j hj q => ?_⟩
    · rw [← e, dl_s S.s2, e]; ring
    · rw [← e, dl, h.sym' S, h.sym' S, S.s2, mul_neg, ← e, dl]; ring
    · obtain ⟨j, hj⟩ := mi i hi; exact hj (by rw [e, q, zero_mul])
    · obtain ⟨i, hi⟩ := mj j hj; exact hi (by rw [e, q, mul_zero])
  obtain ⟨ξ, ε, e⟩ := h.one
  obtain ⟨i0, hi0⟩ := mj j0 S.mv
  have x0 : ε j0 ≠ 0 := fun q => hi0 (by rw [e, q, mul_zero])
  rcases x0.lt_or_gt with q | q
  · exact ⟨ξ, ε, e, q, fin ξ ε e q⟩
  · have e' : ∀ i j, dl s N i j = (-ξ i) * (-ε j) := fun i j => by rw [e]; ring
    exact ⟨fun i => -ξ i, fun j => -ε j, e', by simpa using q, fin _ _ e' (by simpa using q)⟩

/-- (3): the moved matrix is A + ξ' ε' -/
theorem fl_fac {ξ : I → ℝ} {ε : J → ℝ} (e : ∀ i j, dl s N i j = ξ i * ε j) (e0 : ε j0 < 0) (t : ℝ) (i : I) (j : J) :
    fl s j0 t N i j = (N i j + N (s i) j) / 2 + (if 0 ≤ ξ i then ξ i else Real.exp t * ξ i) * (if ε j ≤ 0 then ε j else (Real.exp t)⁻¹ * ε j) := by
  have l0 := (Real.exp_pos t).ne'
  rcases lt_trichotomy (ξ i) 0 with x | x | x
  · have t1 : th s j0 t N i = Real.exp t := by rw [th, e, sg_pos (mul_pos_of_neg_of_neg x e0), mul_one]
    rw [ite_eq_right (not_le.2 x)]
    split_ifs with y
    · rw [fl_pos (by rw [e]; exact mul_nonneg_of_nonpos_of_nonpos x.le y), t1, e]; ring
    · rw [fl_neg (by rw [e]; exact mul_nonpos_of_nonpos_of_nonneg x.le (not_le.1 y).le)]
      have := e i j
      rw [dl] at this
      field_simp; linarith
  · rw [fl_neg (by rw [e, x, zero_mul]), x]
    have := e i j
    rw [dl, x] at this
    simp; linarith
  · have t1 : th s j0 t N i = (Real.exp t)⁻¹ := by rw [th, e, sg_neg (mul_neg_of_pos_of_neg x e0), mul_neg, mul_one, Real.exp_neg]
    rw [ite_eq_left x.le]
    split_ifs with y
    · rw [fl_neg (by rw [e]; exact mul_nonpos_of_nonneg_of_nonpos x.le y)]
      have := e i j
      rw [dl] at this
      linarith
    · rw [fl_pos (by rw [e]; exact mul_nonneg x.le (not_le.1 y).le), t1, e]; ring

/-- (3), (4): the relation of four rows of a scaled moved matrix -/
theorem row_rel (S : Sys inc s u j0) (h : Sy inc s u N) (t : ℝ) {c : I → ℝ} {r : J → ℝ} (hc : ∀ i, 0 < c i) {M : I → J → ℝ} (hM : ∀ i j, M i j = c i * r j * fl s j0 t N i j)
    (i i1 : I) (h1 : s i1 ≠ i1) : ∃ x y : ℝ, ∀ j, (c i)⁻¹ * M i j - (c (s i))⁻¹ * M (s i) j = x * M i1 j + y * M (s i1) j := by
  obtain ⟨ξ, ε, e, e0, xs, -, x0, -⟩ := h.coords S
  have l0 := Real.exp_pos t
  have key : ∀ i j, (c i)⁻¹ * M i j - (c (s i))⁻¹ * M (s i) j = (1 + Real.exp t) * ξ i * (r j * (if ε j ≤ 0 then ε j else (Real.exp t)⁻¹ * ε j)) := fun i j => by
    have a : (c i)⁻¹ * M i j - (c (s i))⁻¹ * M (s i) j = r j * (fl s j0 t N i j - fl s j0 t N (s i) j) := by
      rw [hM, hM]; have := (hc i).ne'; have := (hc (s i)).ne'; field_simp
    rw [a, fl_fac e e0, fl_fac e e0, S.s2, xs]
    rcases lt_trichotomy (ξ i) 0 with x | x | x
    · rw [ite_eq_right (not_le.2 x), ite_eq_left (by linarith : 0 ≤ -ξ i)]; ring
    · rw [x]; simp only [neg_zero, le_refl, ↓reduceIte, mul_zero, zero_mul, add_zero]; ring
    · rw [ite_eq_left x.le, ite_eq_right (by linarith : ¬ 0 ≤ -ξ i)]; ring
  have n := x0 i1 h1
  refine ⟨ξ i / ξ i1 * (c i1)⁻¹, -(ξ i / ξ i1 * (c (s i1))⁻¹), fun j => ?_⟩
  have : ξ i / ξ i1 * (c i1)⁻¹ * M i1 j + -(ξ i / ξ i1 * (c (s i1))⁻¹) * M (s i1) j = ξ i / ξ i1 * ((c i1)⁻¹ * M i1 j - (c (s i1))⁻¹ * M (s i1) j) := by ring
  rw [this, key, key]; field_simp

/-- (3), (4): the relation of four columns -/
theorem col_rel (S : Sys inc s u j0) (h : Sy inc s u N) (t : ℝ) {c : I → ℝ} {r : J → ℝ} (hr : ∀ j, 0 < r j) {M : I → J → ℝ} (hM : ∀ i j, M i j = c i * r j * fl s j0 t N i j)
    (j j1 : J) (h1 : u j1 ≠ j1) : ∃ x y : ℝ, ∀ i, (r j)⁻¹ * M i j - (r (u j))⁻¹ * M i (u j) = x * M i j1 + y * M i (u j1) := by
  obtain ⟨ξ, ε, e, e0, -, es, -, y0⟩ := h.coords S
  have l0 := Real.exp_pos t
  have key : ∀ j i, (r j)⁻¹ * M i j - (r (u j))⁻¹ * M i (u j) = (1 + (Real.exp t)⁻¹) * ε j * (c i * (if 0 ≤ ξ i then ξ i else Real.exp t * ξ i)) := fun j i => by
    have a : (r j)⁻¹ * M i j - (r (u j))⁻¹ * M i (u j) = c i * (fl s j0 t N i j - fl s j0 t N i (u j)) := by
      rw [hM, hM]; have := (hr j).ne'; have := (hr (u j)).ne'; field_simp
    rw [a, fl_fac e e0, fl_fac e e0, h.sym' S, h.sym, es]
    rcases lt_trichotomy (ε j) 0 with x | x | x
    · rw [ite_eq_left x.le, ite_eq_right (by linarith : ¬ -ε j ≤ 0)]; ring
    · rw [x]; simp only [neg_zero, le_refl, ↓reduceIte, mul_zero, zero_mul, add_zero]; ring
    · rw [ite_eq_right (not_le.2 x), ite_eq_left (by linarith : -ε j ≤ 0)]; ring
  have n := y0 j1 h1
  refine ⟨ε j / ε j1 * (r j1)⁻¹, -(ε j / ε j1 * (r (u j1))⁻¹), fun i => ?_⟩
  have : ε j / ε j1 * (r j1)⁻¹ * M i j1 + -(ε j / ε j1 * (r (u j1))⁻¹) * M i (u j1) = ε j / ε j1 * ((r j1)⁻¹ * M i j1 - (r (u j1))⁻¹ * M i (u j1)) := by ring
  rw [this, key, key]; field_simp

/-- (4): the quotient of the first two coefficients is determined -/
theorem quot_unique (hS : Sep inc) {M : I → J → ℝ} (h : PP inc M) {i i' i1 i1' : I} (h1 : i' ≠ i1) (h2 : i' ≠ i1') {a b x y a' b' x' y' : ℝ} (ha : a ≠ 0) (ha' : a' ≠ 0)
    (e : ∀ j, a * M i j - b * M i' j = x * M i1 j + y * M i1' j) (e' : ∀ j, a' * M i j - b' * M i' j = x' * M i1 j + y' * M i1' j) : b / a = b' / a' := by
  have := indep3 hS h h1 h2 (p := a * b' - a' * b) (q := a * x' - a' * x) (r := a * y' - a' * y) (fun c => by linear_combination a' * e c - a * e' c)
  rw [div_eq_div_iff ha ha']; linarith

/-- a bounded function has a limit along an ultrafilter -/
theorem ultra_lim {Ω : Type} (F : Ultrafilter Ω) (f : Ω → ℝ) {K : ℝ} (hK : ∀ᶠ ω in F, |f ω| ≤ K) : ∃ x, Tendsto f F (𝓝 x) := by
  have hc : IsCompact (Set.Icc (-K) K) := isCompact_Icc
  obtain ⟨x, -, hx⟩ := hc.ultrafilter_le_nhds (F.map f) (by
    rw [Filter.le_principal_iff]
    exact hK.mono fun ω h => abs_le.1 h)
  exact ⟨x, hx⟩

/-- (4): the quotient of the first two coefficients has a limit > 0 along an ultrafilter -/
theorem quot_lim (hS : Sep inc) {Ω : Type} (F : Ultrafilter Ω) {M : Ω → I → J → ℝ} {M0 : I → J → ℝ} (h : PP inc M0) (hM : ∀ i j, Tendsto (fun ω => M ω i j) F (𝓝 (M0 i j)))
    {i i' i1 i1' : I} (h1 : i ≠ i1) (h2 : i ≠ i1') (h3 : i' ≠ i1) (h4 : i' ≠ i1') (h5 : i1 ≠ i1') {a b x y : Ω → ℝ} (ha : ∀ ω, 0 < a ω) (hb : ∀ ω, 0 < b ω)
    (e : ∀ ω j, a ω * M ω i j - b ω * M ω i' j = x ω * M ω i1 j + y ω * M ω i1' j) : ∃ ρ, 0 < ρ ∧ Tendsto (fun ω => b ω / a ω) F (𝓝 ρ) := by
  let n : Ω → ℝ := fun ω => a ω + b ω + |x ω| + |y ω|
  have n0 : ∀ ω, 0 < n ω := fun ω => by have := ha ω; have := hb ω; positivity
  have bd : ∀ (f : Ω → ℝ), (∀ ω, |f ω| ≤ n ω) → ∃ z, Tendsto (fun ω => f ω / n ω) F (𝓝 z) := fun f hf =>
    ultra_lim F _ (K := 1) (Eventually.of_forall fun ω => by rw [abs_div, abs_of_pos (n0 ω), div_le_one (n0 ω)]; exact hf ω)
  obtain ⟨a', la⟩ := bd a fun ω => by rw [abs_of_pos (ha ω)]; have := hb ω; have := abs_nonneg (x ω); have := abs_nonneg (y ω); simp only [n]; linarith
  obtain ⟨b', lb⟩ := bd b fun ω => by rw [abs_of_pos (hb ω)]; have := ha ω; have := abs_nonneg (x ω); have := abs_nonneg (y ω); simp only [n]; linarith
  obtain ⟨x', lx⟩ := bd x fun ω => by have := ha ω; have := hb ω; have := abs_nonneg (y ω); simp only [n]; linarith
  obtain ⟨y', ly⟩ := bd y fun ω => by have := ha ω; have := hb ω; have := abs_nonneg (x ω); simp only [n]; linarith
  have E : ∀ j, a' * M0 i j - b' * M0 i' j = x' * M0 i1 j + y' * M0 i1' j := fun j => by
    refine tendsto_nhds_unique (((la.mul (hM i j)).sub (lb.mul (hM i' j)))) ((((lx.mul (hM i1 j)).add (ly.mul (hM i1' j)))).congr fun ω => ?_)
    have := e ω j
    have := (n0 ω).ne'
    field_simp
    linarith
  have sum : a' + b' + |x'| + |y'| = 1 := by
    refine tendsto_nhds_unique (((la.add lb).add lx.abs).add ly.abs) (tendsto_const_nhds.congr fun ω => ?_)
    have := (n0 ω).ne'
    rw [abs_div, abs_div, abs_of_pos (n0 ω), ← add_div, ← add_div, ← add_div]
    exact (div_self this).symm
  have a0 : 0 ≤ a' := ge_of_tendsto' la fun ω => (div_pos (ha ω) (n0 ω)).le
  have b0 : 0 ≤ b' := ge_of_tendsto' lb fun ω => (div_pos (hb ω) (n0 ω)).le
  have rest : ∀ {k : I} {p : ℝ}, k ≠ i1 → k ≠ i1' → (∀ j, p * M0 k j + -x' * M0 i1 j + -y' * M0 i1' j = 0) → p = 0 ∧ x' = 0 ∧ y' = 0 := fun {k p} k1 k2 h0 => by
    have p0 := indep3 hS h k1 k2 h0
    have q0 := indep3 hS h (i := i1) (j := k) (k := i1') (p := -x') (q := p) (r := -y') k1.symm h5 fun c => by linarith [h0 c]
    have r0 := indep3 hS h (i := i1') (j := k) (k := i1) (p := -y') (q := p) (r := -x') k2.symm h5.symm fun c => by linarith [h0 c]
    exact ⟨p0, by linarith, by linarith⟩
  have a1 : a' ≠ 0 := fun q => by
    obtain ⟨p1, p2, p3⟩ := rest (k := i') (p := -b') h3 h4 fun j => by have := E j; rw [q] at this; linarith
    rw [q, p2, p3] at sum
    simp at sum; linarith
  have b1 : b' ≠ 0 := fun q => by
    obtain ⟨p1, p2, p3⟩ := rest (k := i) (p := a') h1 h2 fun j => by have := E j; rw [q] at this; linarith
    rw [q, p1, p2, p3] at sum
    simp at sum
  refine ⟨b' / a', div_pos (lt_of_le_of_ne b0 b1.symm) (lt_of_le_of_ne a0 a1.symm), (lb.div la a1).congr fun ω => ?_⟩
  have := (n0 ω).ne'
  have := (ha ω).ne'
  show b ω / n ω / (a ω / n ω) = _
  field_simp

/-- (5): the factor l from the matrix -/
theorem factor (S : Sys inc s u j0) (h : Sy inc s u N) (t : ℝ) {c : I → ℝ} {r : J → ℝ} (hc : ∀ i, 0 < c i) (hr : ∀ j, 0 < r j) {M : I → J → ℝ}
    (hM : ∀ i j, M i j = c i * r j * fl s j0 t N i j) {i0 : I} (a : inc i0 j0) (b : ¬ inc (s i0) j0) :
    Real.exp t = (c i0 / c (s i0)) * (r (u j0) / r j0) * (M (s i0) j0 / M i0 (u j0)) := by
  have p := h.pat.pos _ _ b
  have z := h.pat.zero _ _ a
  have d1 : dl s N i0 j0 = - (N (s i0) j0 / 2) := by rw [dl, z]; ring
  have d2 : dl s N i0 (u j0) = N (s i0) j0 / 2 := by rw [dl, h.sym, h.sym' S, z]; ring
  have f1 : fl s j0 t N (s i0) j0 = N (s i0) j0 / 2 * (1 + Real.exp t) := by
    rw [fl_pos (by rw [dl_s S.s2, d1]; linarith), th_s S.s2, th, d1, dl_s S.s2, d1, sg_neg (by linarith), S.s2, z, mul_neg, mul_one, Real.exp_neg, inv_inv]; ring
  have f2 : fl s j0 t N i0 (u j0) = N (s i0) j0 / 2 * (1 + (Real.exp t)⁻¹) := by
    rw [fl_pos (by rw [d2]; linarith), th, d1, d2, sg_neg (by linarith), h.sym, h.sym' S, z, mul_neg, mul_one, Real.exp_neg]; ring
  have l0 := Real.exp_pos t
  have := (hc i0).ne'; have := (hc (s i0)).ne'; have := (hr j0).ne'; have := (hr (u j0)).ne'
  rw [hM, hM, f1, f2]
  have : 1 + Real.exp t ≠ 0 := by positivity
  field_simp
  ring


end mat

section slack

open PT4.GConv

variable {V : Type} {d : ℕ} {v : V → Fin d → ℝ}

/-! ## 1. Matrices and classes -/

section
variable [Finite V]

/-- the matrices with the pattern of v and rank at most d + 1 -/
abbrev MM (v : V → Fin d → ℝ) : Type := {M : V × Fac v → ℝ // Pos v M ∧ finrank ℝ (R M) ≤ d + 1}

omit [Finite V] in
/-- One vector spans a space of dimension at most 1. -/
theorem span_one {E : Type} [AddCommGroup E] [Module ℝ E] (x : E) : finrank ℝ (Submodule.span ℝ {x}) ≤ 1 := by simpa using finrank_span_le_card (R := ℝ) ({x} : Set E)

omit [Finite V] in
/-- Positive factors for the rows and the columns give a slack matrix of the same realization. -/
theorem slack_scale {w : V → Fin d → ℝ} {M M' : V × Fac v → ℝ} (s : IsSlack w M) {c : V → ℝ} {r : Fac v → ℝ} (hc : ∀ i, 0 < c i) (h : ∀ i Z, M' (i, Z) = c i * r Z * M (i, Z)) : IsSlack w M' := by
  obtain ⟨k, a, hk, s⟩ := s
  refine ⟨fun i => c i * k i, fun Z => r Z • a Z, fun i => mul_pos (hc i) (hk i), fun i Z => ?_⟩
  rw [h, s, LinearMap.smul_apply, smul_eq_mul]; ring

/-- (1) -/
theorem exists_cof (hv : IsPolytope v) : ∃ (C : MM v → Cls v) (m : Cls v → MM v), Continuous C ∧ Continuous m ∧ (∀ c, C (m c) = c) ∧ ∀ (M : MM v) (w : Real v), C M = cl w ↔ IsSlack w.1 M.1 := by
  obtain ⟨T, hT⟩ := exists_forest (GConv.graph v)
  obtain ⟨z, hz⟩ := whole hv
  obtain ⟨Θ, h1, -, -, ⟨h4, h5⟩, -⟩ := classes hv hT hz
  obtain ⟨q, hq⟩ := exists_expo hT.2.1
  let N : MM v → NF v T := fun M => ⟨nrm q M.1, nrm_mem hT.1 hq M.2.1 (real_of hv hz M.2.1 M.2.2).2.2⟩
  have cN : Continuous N := by
    refine Continuous.subtype_mk (continuous_pi fun p => ?_) _
    have := nrm_reg (X' := MM v) (co := fun M : MM v => M.1) (v := v) (fun p => MvPolynomial.X p) (fun M => by simpa using M.2.1) q p
    have := reg_continuous (co := fun M : MM v => M.1) continuous_subtype_val this
    simpa using this
  have key : ∀ (M : MM v) (w : Real v), Θ.symm (N M) = cl w ↔ IsSlack w.1 M.1 := fun M w => by
    rw [Equiv.symm_apply_eq, eq_comm, h1]
    refine ⟨fun h => slack_scale h (c := fun i => (mon M.1 (q (.inl i)))⁻¹) (r := fun Z => (mon M.1 (-q (.inr Z)))⁻¹) (fun i => inv_pos.2 (mon_pos M.2.1 _)) fun i Z => ?_, fun h => nrm_slack M.2.1 h q⟩
    have a := (mon_pos M.2.1 (q (.inl i))).ne'
    have b := (mon_pos M.2.1 (-q (.inr Z))).ne'
    show _ = _ * (mon M.1 (q (.inl i)) * M.1 (i, Z) * mon M.1 (-q (.inr Z)))
    field_simp
  refine ⟨fun M => Θ.symm (N M), fun c => ⟨(Θ c).1, (Θ c).2.1, NF.dim (Θ c).2⟩, h5.comp cN, Continuous.subtype_mk (continuous_subtype_val.comp h4) _, fun c => ?_, key⟩
  obtain ⟨w, rfl⟩ := PT4.G.cl_surj c
  exact (key _ w).2 ((h1 w _).1 rfl)

/-- The shape space is a Hausdorff space. Hand proof: `m` is a continuous injective map into a space of matrices. -/
theorem cls_t2 (hv : IsPolytope v) : T2Space (Cls v) := by
  obtain ⟨C, m, -, cm, h, -⟩ := exists_cof hv
  exact T2Space.of_injective_continuous (Function.LeftInverse.injective h) cm

/-- (2) -/
theorem same_iff {C : MM v → Cls v} (hC : ∀ (M : MM v) (w : Real v), C M = cl w ↔ IsSlack w.1 M.1) (M M' : MM v) :
    C M = C M' ↔ ∃ (c : V → ℝ) (r : Fac v → ℝ), (∀ i, 0 < c i) ∧ (∀ Z, 0 < r Z) ∧ ∀ i Z, M'.1 (i, Z) = c i * r Z * M.1 (i, Z) := by
  obtain ⟨w, hw⟩ := PT4.G.cl_surj (C M)
  have s := (hC M w).1 hw.symm
  constructor
  · intro e
    obtain ⟨k', a', hk', s'⟩ := (hC M' w).1 (e.symm.trans hw.symm)
    obtain ⟨k, a, hk, s⟩ := s
    have ex : ∀ Z : Fac v, ∃ i, i ∉ Z.1 := fun Z => (Set.ne_univ_iff_exists_notMem Z.1).1 Z.2.2.1
    have g : ∀ Z, ∃ γ : ℝ, 0 < γ ∧ a' Z = γ • a Z := fun Z => by
      obtain ⟨i, hi⟩ := ex Z
      have p := M.2.1.pos i Z hi
      have p' := M'.2.1.pos i Z hi
      rw [s] at p
      rw [s'] at p'
      have q := (mul_pos_iff_of_pos_left (hk i)).1 p
      have q' := (mul_pos_iff_of_pos_left (hk' i)).1 p'
      obtain ⟨γ, hγ⟩ := PT4.MirC.form_prop w Z (f := a Z) (g := a' Z) (fun h => by rw [h] at q; simp at q)
        (fun i hi => (mul_eq_zero.1 ((s i Z).symm.trans (M.2.1.zero i Z hi))).resolve_left (hk i).ne')
        (fun i hi => (mul_eq_zero.1 ((s' i Z).symm.trans (M'.2.1.zero i Z hi))).resolve_left (hk' i).ne')
      refine ⟨γ, ?_, hγ⟩
      rw [hγ, LinearMap.smul_apply, smul_eq_mul] at q'
      exact (mul_pos_iff_of_pos_right q).1 q'
    choose γ g0 g1 using g
    refine ⟨fun i => k' i / k i, γ, fun i => div_pos (hk' i) (hk i), g0, fun i Z => ?_⟩
    rw [s, s', g1, LinearMap.smul_apply, smul_eq_mul]
    have := (hk i).ne'
    field_simp
  · rintro ⟨c, r, hc, -, h⟩
    rw [← hw, eq_comm, hC]
    exact slack_scale s hc h

end

/-! ## 2. The action on the facets -/

section
variable {s : V ≃ V}

/-- `s (s Z) = Z`. -/
theorem img_img (s2 : ∀ i, s (s i) = i) (Z : Set V) : s '' (s '' Z) = Z := by
  rw [← Set.image_comp, show (s ∘ s : V → V) = id from funext s2, Set.image_id]

/-- `i` is in `s Z` if and only if `s i` is in `Z`. -/
theorem mem_img (s2 : ∀ i, s (s i) = i) (Z : Set V) (i : V) : i ∈ s '' Z ↔ s i ∈ Z :=
  ⟨by rintro ⟨j, hj, rfl⟩; rwa [s2], fun h => ⟨s i, h, s2 i⟩⟩

/-- An automorphism takes facets to facets. -/
theorem facet_img (hs : IsCombIso v v s) (s2 : ∀ i, s (s i) = i) {Z : Set V} (h : PT4Fin.IsFacet v Z) : PT4Fin.IsFacet v (s '' Z) := by
  refine ⟨(hs Z).1 h.1, fun q => h.2.1 ?_, fun Z' hZ' h' => ?_⟩
  · rw [← img_img s2 Z, q]; rw [Set.image_univ, s.surjective.range_eq]
  · have a := h.2.2 (s '' Z') ((hs Z').1 hZ') (by rw [← img_img s2 Z]; exact Set.image_mono h')
    rcases a with a | a
    · left; rw [← a, img_img s2]
    · right; rw [← img_img s2 Z', a]; rw [Set.image_univ, s.surjective.range_eq]

/-- the facet sZ -/
def uF (hs : IsCombIso v v s) (s2 : ∀ i, s (s i) = i) (Z : Fac v) : Fac v := ⟨s '' Z.1, facet_img hs s2 Z.2⟩

/-- The vertices of the facet `s Z`. -/
theorem mem_uF (hs : IsCombIso v v s) (s2 : ∀ i, s (s i) = i) (Z : Fac v) (i : V) : i ∈ (uF hs s2 Z).1 ↔ s i ∈ Z.1 := mem_img s2 Z.1 i

/-- `s (s Z) = Z` for facets. -/
theorem uF_uF (hs : IsCombIso v v s) (s2 : ∀ i, s (s i) = i) (Z : Fac v) : uF hs s2 (uF hs s2 Z) = Z := Subtype.ext (img_img s2 Z.1)

/-- the incidence relation -/
def Inc (v : V → Fin d → ℝ) (i : V) (Z : Fac v) : Prop := i ∈ Z.1

/-- The two words for the pattern agree. -/
theorem pp_iff {M : V × Fac v → ℝ} : PP (Inc v) (fun i Z => M (i, Z)) ↔ Pos v M := ⟨fun h => ⟨h.zero, h.pos⟩, fun h => ⟨h.zero, h.pos⟩⟩

variable [Finite V]

/-- Two vertices are separated by a facet. -/
theorem sepV (hv : IsPolytope v) : Sep (Inc v) := fun i i' h => by
  have := Fintype.ofFinite V
  obtain ⟨Z, h1, h2⟩ := fac_sep v {i} ((isFace_vf v _).1 (PT4Fin.face_vertex v hv.2 i)) i' (fun q => h q.symm)
  exact ⟨Z, h1 rfl, h2⟩

omit [Finite V] in
/-- Two facets are separated by a vertex. -/
theorem sepF : Sep fun (Z : Fac v) i => Inc v i Z := fun Z Z' h => by
  by_contra q
  push Not at q
  rcases Z.2.2.2 Z'.1 Z'.2.1 (fun i hi => q i hi) with a | a
  · exact h (Subtype.ext a.symm)
  · exact Z'.2.2.1 a

/-- The vertices, the facets and the involution satisfy the hypotheses of the first part. -/
theorem sys (hv : IsPolytope v) (hs : IsCombIso v v s) (s2 : ∀ i, s (s i) = i) {Z0 : Fac v} (h0 : uF hs s2 Z0 ≠ Z0) : Sys (Inc v) s (uF hs s2) Z0 where
  s2 := s2
  u2 := uF_uF hs s2
  cov i Z := by show s i ∈ (uF hs s2 Z).1 ↔ i ∈ Z.1; rw [mem_uF, s2]
  sepI := sepV hv
  sepJ := sepF
  mv := h0

/-- (3) -/
theorem act_cof {C : MM v → Cls v} (hC : ∀ (M : MM v) (w : Real v), C M = cl w ↔ IsSlack w.1 M.1) (hs : IsCombIso v v s) (s2 : ∀ i, s (s i) = i) (M : MM v) :
    ∃ M' : MM v, (∀ i Z, M'.1 (i, Z) = M.1 (s i, uF hs s2 Z)) ∧ act hs (C M) = C M' := by
  obtain ⟨w, hw⟩ := PT4.G.cl_surj (C M)
  obtain ⟨k, a, hk, h⟩ := (hC M w).1 hw.symm
  have sl : IsSlack (ren hs w).1 fun p : V × Fac v => M.1 (s p.1, uF hs s2 p.2) := ⟨fun i => k (s i), fun Z => a (uF hs s2 Z), fun i => hk _, fun i Z => h _ _⟩
  have ps : Pos v fun p : V × Fac v => M.1 (s p.1, uF hs s2 p.2) :=
    ⟨fun i Z hi => M.2.1.zero _ _ (by rw [mem_uF, s2]; exact hi), fun i Z hi => M.2.1.pos _ _ (by rw [mem_uF, s2]; exact hi)⟩
  refine ⟨⟨_, ps, slack_rank sl⟩, fun i Z => rfl, ?_⟩
  rw [← hw, act_cl, eq_comm, hC]
  exact sl

/-- (4): a continuous symmetric slack matrix for the fixed classes -/
theorem exists_sym {C : MM v → Cls v} {m : Cls v → MM v} (hC : ∀ (M : MM v) (w : Real v), C M = cl w ↔ IsSlack w.1 M.1) (cm : Continuous m) (hm : ∀ c, C (m c) = c)
    (hs : IsCombIso v v s) (s2 : ∀ i, s (s i) = i) :
    ∃ n : Fix hs → MM v, Continuous n ∧ (∀ k, C (n k) = k.1) ∧ ∀ k i Z, (n k).1 (s i, uF hs s2 Z) = (n k).1 (i, Z) := by
  have key : ∀ k : Fix hs, ∃ (c : V → ℝ) (r : Fac v → ℝ), (∀ i, 0 < c i) ∧ (∀ Z, 0 < r Z) ∧
      ∀ i Z, Real.sqrt ((m k.1).1 (i, Z) * (m k.1).1 (s i, uF hs s2 Z)) = c i * r Z * (m k.1).1 (i, Z) := fun k => by
    obtain ⟨M', h1, h2⟩ := act_cof hC hs s2 (m k.1)
    have h3 : C (m k.1) = C M' := by rw [← h2, hm]; exact k.2.symm
    obtain ⟨c, r, hc, hr, h⟩ := (same_iff hC _ _).1 h3
    refine ⟨fun i => Real.sqrt (c i), fun Z => Real.sqrt (r Z), fun i => Real.sqrt_pos.2 (hc i), fun Z => Real.sqrt_pos.2 (hr Z), fun i Z => ?_⟩
    have n0 := (m k.1).2.1.nn i Z
    rw [← h1, h]
    have : (m k.1).1 (i, Z) * (c i * r Z * (m k.1).1 (i, Z)) = (c i * r Z) * ((m k.1).1 (i, Z)) ^ 2 := by ring
    rw [this, Real.sqrt_mul (mul_pos (hc i) (hr Z)).le, Real.sqrt_sq n0, Real.sqrt_mul (hc i).le]
  have ps : ∀ k : Fix hs, Pos v fun p : V × Fac v => Real.sqrt ((m k.1).1 p * (m k.1).1 (s p.1, uF hs s2 p.2)) := fun k => by
    obtain ⟨c, r, hc, hr, h⟩ := key k
    exact ⟨fun i Z hi => by rw [h, (m k.1).2.1.zero i Z hi, mul_zero], fun i Z hi => by rw [h]; exact mul_pos (mul_pos (hc i) (hr Z)) ((m k.1).2.1.pos i Z hi)⟩
  have sl : ∀ (k : Fix hs) (w : Real v), IsSlack w.1 (m k.1).1 → IsSlack w.1 fun p : V × Fac v => Real.sqrt ((m k.1).1 p * (m k.1).1 (s p.1, uF hs s2 p.2)) := fun k w hw => by
    obtain ⟨c, r, hc, hr, h⟩ := key k
    exact slack_scale hw hc h
  have ex : ∀ k : Fix hs, ∃ w : Real v, C (m k.1) = cl w ∧ IsSlack w.1 (m k.1).1 := fun k => by
    obtain ⟨w, hw⟩ := PT4.G.cl_surj (C (m k.1))
    exact ⟨w, hw.symm, (hC _ w).1 hw.symm⟩
  refine ⟨fun k => ⟨_, ps k, by obtain ⟨w, -, hw⟩ := ex k; exact slack_rank (sl k w hw)⟩, ?_, fun k => ?_, fun k i Z => ?_⟩
  · refine Continuous.subtype_mk (continuous_pi fun p => ?_) _
    have c1 : ∀ p, Continuous fun k : Fix hs => (m k.1).1 p := fun p => (continuous_apply p).comp (continuous_subtype_val.comp (cm.comp continuous_subtype_val))
    exact ((c1 p).mul (c1 _)).sqrt
  · obtain ⟨w, h1, hw⟩ := ex k
    rw [(hC _ w).2 (sl k w hw), ← h1, hm]
  · show Real.sqrt _ = Real.sqrt _
    simp only [s2, uF_uF]
    rw [mul_comm]

/-! ## 3. The rank of the differences -/

/-- (5): from one realization with a mirror a triangular table of vertices and facets -/
theorem table (w : Real v) {h : Dual ℝ (Eh d)} {n : Fin d → ℝ} (M : Mirror w.1 s h n) :
    ∃ (r : ℕ) (j : Fin r → V) (z : Fin r → Fac v), d ≤ r ∧ (∀ k l, l < k → j l ∈ (z k).1 ∧ s (j l) ∈ (z k).1) ∧ ∀ k, ¬ (j k ∈ (z k).1 ∧ s (j k) ∈ (z k).1) := by
  have s2 := mirror_invol w.2.1 M
  let p : V → Eh d := fun i => hom w.1 i + hom w.1 (s i)
  have ps : ∀ i, p (s i) = p i := fun i => by show hom w.1 (s i) + hom w.1 (s (s i)) = _; rw [s2, add_comm]
  have face : ∀ G, Vf p G → Vf (hom v) G := fun G ⟨f, f0, f1⟩ => by
    have e : ∀ i, (f + (f - (2 * f (0, n)) • h)) (hom w.1 i) = f (p i) := fun i => by
      show f (1, w.1 i) + (f (1, w.1 i) - 2 * f (0, n) * h (1, w.1 i)) = f ((1, w.1 i) + (1, w.1 (s i)))
      rw [map_add, M.val]; ring
    exact (isFace_vf v G).1 ((real_face w G).1 ((isFace_vf w.1 G).2 ⟨_, fun i hi => by rw [e]; exact f0 i hi, fun i hi => by rw [e]; exact f1 i hi⟩))
  have h1 : ∀ G, Vf p G → ∀ j, j ∉ G → ∃ z : Fac v, G ⊆ {i | i ∈ z.1 ∧ s i ∈ z.1} ∧ j ∉ {i | i ∈ z.1 ∧ s i ∈ z.1} := fun G hG j hj => by
    obtain ⟨Z, a, b⟩ := fac_sep v G (face G hG) j hj
    refine ⟨Z, fun i hi => ⟨a hi, a ?_⟩, fun q => b q.1⟩
    obtain ⟨f, f0, f1⟩ := hG
    by_contra q
    have := f1 _ q
    rw [ps, f0 i hi] at this
    exact lt_irrefl _ this
  have h0 : Vf p ∅ := by
    obtain ⟨f, -, f1⟩ := vf_empty w.1
    exact ⟨f, fun i hi => absurd hi (Set.notMem_empty i), fun i _ => by show 0 < f (_ + _); rw [map_add]; exact add_pos (f1 _ (Set.notMem_empty _)) (f1 _ (Set.notMem_empty _))⟩
  obtain ⟨j, z, -, b, c⟩ := flag (F := Fac v) (Zf := fun z => {i | i ∈ z.1 ∧ s i ∈ z.1}) h1 h0 (vf_univ p)
  refine ⟨_, j, z, ?_, b, c⟩
  -- the rank
  have sp := PT4Fin.span_of_affine w.1 w.2.1.1
  have le : (⊤ : Submodule ℝ (Eh d)) ≤ Submodule.span ℝ (p '' Set.univ) ⊔ Submodule.span ℝ {((0, n) : Eh d)} := by
    rw [← sp, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have e : ((1, w.1 i) : Eh d) = (1 / 2 : ℝ) • p i + h (1, w.1 i) • (0, n) := by
      show _ = (1 / 2 : ℝ) • ((1, w.1 i) + (1, w.1 (s i))) + _
      rw [M.map]
      refine Prod.ext ?_ (funext fun m => ?_)
      · simp; norm_num
      · simp; ring
    show ((1, w.1 i) : Eh d) ∈ _
    rw [e]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, trivial, rfl⟩)) (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
  have a := Submodule.finrank_mono le
  rw [finrank_top, PT4Fin.finrank_Eh] at a
  have b' := Submodule.finrank_add_le_finrank_add_finrank (Submodule.span ℝ (p '' Set.univ)) (Submodule.span ℝ {((0, n) : Eh d)})
  have c' : finrank ℝ (Submodule.span ℝ {((0, n) : Eh d)}) ≤ 1 := span_one _
  exact Nat.le_of_succ_le_succ (a.trans (b'.trans (Nat.add_le_add_left c' _)))

/-- the rows (N_i + N_si)/2 -/
noncomputable def av (s : V ≃ V) (N : V × Fac v → ℝ) (i : V) : Fac v → ℝ := fun Z => (N (i, Z) + N (s i, Z)) / 2

/-- the span of the rows (N_i + N_si)/2 -/
noncomputable def AV (s : V ≃ V) (N : V × Fac v → ℝ) : Submodule ℝ (Fac v → ℝ) := Submodule.span ℝ (Set.range (av s N))

omit [Finite V] in
/-- The mean rows are in the row space. -/
theorem av_le (s : V ≃ V) (N : V × Fac v → ℝ) : AV s N ≤ R N := Submodule.span_le.2 (by
  rintro _ ⟨i, rfl⟩
  have e : av s N i = (1 / 2 : ℝ) • (fun Z => N (i, Z)) + (1 / 2 : ℝ) • (fun Z => N (s i, Z)) := by funext Z; simp [av]; ring
  rw [e]
  exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨s i, rfl⟩)))

omit [Finite V] in
/-- The difference rows are in the row space. -/
theorem dl_mem (s : V ≃ V) (N : V × Fac v → ℝ) (i : V) : (fun Z => dl s (fun i Z => N (i, Z)) i Z) ∈ R N := by
  have e : (fun Z => dl s (fun i Z => N (i, Z)) i Z) = (1 / 2 : ℝ) • (fun Z => N (i, Z)) + (-(1 / 2) : ℝ) • (fun Z => N (s i, Z)) := by funext Z; simp [dl]; ring
  rw [e]
  exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨s i, rfl⟩))

omit [Finite V] in
/-- u keeps the rows (N_i + N_si)/2 -/
theorem av_u (hs : IsCombIso v v s) (s2 : ∀ i, s (s i) = i) {N : V × Fac v → ℝ} (hN : ∀ i Z, N (s i, uF hs s2 Z) = N (i, Z)) : ∀ y ∈ AV s N, ∀ Z, y (uF hs s2 Z) = y Z := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    intro Z
    have := hN (s i) Z
    rw [s2] at this
    show (N (i, uF hs s2 Z) + N (s i, uF hs s2 Z)) / 2 = (N (i, Z) + N (s i, Z)) / 2
    rw [hN, this]; ring
  | zero => intro Z; rfl
  | add y y' _ _ h h' => intro Z; show y _ + y' _ = y _ + y' _; rw [h, h']
  | smul c y _ h => intro Z; show c * y _ = c * y _; rw [h]

/-- (6): the differences have rank one in EVERY symmetric matrix of the pattern -/
theorem rank_one {r : ℕ} {j : Fin r → V} {z : Fin r → Fac v} (hr : d ≤ r) (t1 : ∀ k l, l < k → j l ∈ (z k).1 ∧ s (j l) ∈ (z k).1) (t2 : ∀ k, ¬ (j k ∈ (z k).1 ∧ s (j k) ∈ (z k).1))
    (hs : IsCombIso v v s) (s2 : ∀ i, s (s i) = i) (N : MM v) (hN : ∀ i Z, N.1 (s i, uF hs s2 Z) = N.1 (i, Z)) :
    ∃ (ξ : V → ℝ) (ε : Fac v → ℝ), ∀ i Z, dl s (fun i Z => N.1 (i, Z)) i Z = ξ i * ε Z := by
  -- the rank of the rows A_i
  have a1 : r ≤ finrank ℝ (AV s N.1) := by
    let φ : (Fac v → ℝ) →ₗ[ℝ] (Fin r → ℝ) := LinearMap.pi fun k => LinearMap.proj (z k)
    have li : LinearIndependent ℝ (φ ∘ fun k => av s N.1 (j k)) := by
      refine (tri (finrank_fin_fun ℝ) _ (fun k => (LinearMap.proj k : (Fin r → ℝ) →ₗ[ℝ] ℝ)) (fun k l hl => ?_) fun k => ?_).1
      · obtain ⟨x, y⟩ := t1 k l hl
        show (N.1 (j l, z k) + N.1 (s (j l), z k)) / 2 = 0
        rw [N.2.1.zero _ _ x, N.2.1.zero _ _ y]; norm_num
      · show (N.1 (j k, z k) + N.1 (s (j k), z k)) / 2 ≠ 0
        have x := N.2.1.nn (j k) (z k)
        have y := N.2.1.nn (s (j k)) (z k)
        by_cases q : j k ∈ (z k).1
        · have := N.2.1.pos _ _ fun q' => t2 k ⟨q, q'⟩
          positivity
        · have := N.2.1.pos _ _ q
          positivity
    have li' := li.of_comp φ
    have := finrank_span_eq_card li'
    rw [Fintype.card_fin] at this
    rw [← this]
    exact Submodule.finrank_mono (Submodule.span_mono (by rintro _ ⟨k, rfl⟩; exact ⟨j k, rfl⟩))
  let W : Submodule ℝ (Fac v → ℝ) := Submodule.span ℝ (Set.range fun i Z => dl s (fun i Z => N.1 (i, Z)) i Z)
  have wu : ∀ y ∈ W, ∀ Z, y (uF hs s2 Z) = - y Z := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      intro Z
      have := hN (s i) Z
      rw [s2] at this
      show (N.1 (i, uF hs s2 Z) - N.1 (s i, uF hs s2 Z)) / 2 = - ((N.1 (i, Z) - N.1 (s i, Z)) / 2)
      rw [hN, this]; ring
    | zero => intro Z; simp
    | add y y' _ _ h h' => intro Z; show y _ + y' _ = -(y _ + y' _); rw [h, h']; ring
    | smul c y _ h => intro Z; show c * y _ = -(c * y _); rw [h]; ring
  have dis : AV s N.1 ⊓ W = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro y ⟨h1, h2⟩
    funext Z
    have a := av_u hs s2 hN y h1 Z
    have b := wu y h2 Z
    show y Z = 0
    linarith
  have sm := Submodule.finrank_sup_add_finrank_inf_eq (AV s N.1) W
  rw [dis, finrank_bot] at sm
  have up : finrank ℝ (AV s N.1 ⊔ W : Submodule ℝ (Fac v → ℝ)) ≤ d + 1 := (Submodule.finrank_mono (sup_le (av_le s N.1) (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact dl_mem s N.1 i)))).trans N.2.2
  have w1 : finrank ℝ W ≤ 1 := by omega
  obtain ⟨⟨ε, hε⟩, h⟩ := finrank_le_one_iff.1 w1
  have : ∀ i, ∃ c : ℝ, ∀ Z, dl s (fun i Z => N.1 (i, Z)) i Z = c * ε Z := fun i => by
    obtain ⟨c, hc⟩ := h ⟨_, Submodule.subset_span ⟨i, rfl⟩⟩
    exact ⟨c, fun Z => (congrFun (congrArg Subtype.val hc) Z).symm⟩
  choose ξ hξ using this
  exact ⟨ξ, ε, hξ⟩

/-- (7): the moved matrix has rank at most d + 1 -/
theorem flow_rank (hv : IsPolytope v) (hs : IsCombIso v v s) (s2 : ∀ i, s (s i) = i) {Z0 : Fac v} (h0 : uF hs s2 Z0 ≠ Z0) (N : MM v)
    (S : Sy (Inc v) s (uF hs s2) fun i Z => N.1 (i, Z)) (t : ℝ) : finrank ℝ (R fun p : V × Fac v => fl s Z0 t (fun i Z => N.1 (i, Z)) p.1 p.2) ≤ d + 1 := by
  obtain ⟨ξ, ε, e, e0, -, es, x0, -⟩ := S.coords (sys hv hs s2 h0)
  let ε' : Fac v → ℝ := fun Z => if ε Z ≤ 0 then ε Z else (Real.exp t)⁻¹ * ε Z
  have h1 : (R fun p : V × Fac v => fl s Z0 t (fun i Z => N.1 (i, Z)) p.1 p.2) ≤ AV s N.1 ⊔ Submodule.span ℝ {ε'} := Submodule.span_le.2 (by
    rintro _ ⟨i, rfl⟩
    have q : (fun Z => fl s Z0 t (fun i Z => N.1 (i, Z)) i Z) = av s N.1 i + (if 0 ≤ ξ i then ξ i else Real.exp t * ξ i) • ε' := funext fun Z => fl_fac e e0 t i Z
    show (fun Z => fl s Z0 t (fun i Z => N.1 (i, Z)) i Z) ∈ _
    rw [q]
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨i, rfl⟩) (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
  have h2 := Submodule.finrank_mono h1
  have h3 := Submodule.finrank_add_le_finrank_add_finrank (AV s N.1) (Submodule.span ℝ {ε'})
  have h4 : finrank ℝ (Submodule.span ℝ {ε'}) ≤ 1 := span_one _
  have lt : AV s N.1 < R N.1 := by
    refine lt_of_le_of_ne (av_le s N.1) fun q => ?_
    obtain ⟨i, i1, i2⟩ := sepF Z0 (uF hs s2 Z0) h0.symm
    have n0 : dl s (fun i Z => N.1 (i, Z)) i Z0 ≠ 0 := by
      have a : i ∈ Z0.1 := i1
      have b : s i ∉ Z0.1 := fun q => i2 ((mem_uF hs s2 Z0 i).2 q)
      have := N.2.1.pos _ _ b
      show (N.1 (i, Z0) - N.1 (s i, Z0)) / 2 ≠ 0
      rw [N.2.1.zero _ _ a]
      intro q; linarith
    have a := av_u hs s2 S.sym _ (by rw [q]; exact dl_mem s N.1 i) Z0
    have a : dl s (fun i Z => N.1 (i, Z)) i (uF hs s2 Z0) = dl s (fun i Z => N.1 (i, Z)) i Z0 := a
    rw [e, e, es] at a
    rw [e] at n0
    exact n0 (by linarith)
  have h5 := Submodule.finrank_lt_finrank_of_lt lt
  have := N.2.2
  omega

end


/-- rank at most n is a closed condition -/
theorem rank_closed [Finite V] (n : ℕ) : IsClosed {M : V × Fac v → ℝ | finrank ℝ (R M) ≤ n} := by
  have := Fintype.ofFinite V
  have e : {M : V × Fac v → ℝ | finrank ℝ (R M) ≤ n} = ⋂ (a : Fin (n + 1) → V), ⋂ (b : Fin (n + 1) → Fac v), {M | ((Matrix.of fun i Z => M (i, Z)).submatrix a b).det = 0} := by
    ext M
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rw [← rank_R, rank_le_iff]
  rw [e]
  refine isClosed_iInter fun a => isClosed_iInter fun b => isClosed_eq (Continuous.matrix_det ?_) continuous_const
  exact continuous_matrix fun k l => continuous_apply (a k, b l)

/-- the flow of a symmetric matrix is continuous in the matrix and in t -/
theorem fl_cont {X I J : Type} [TopologicalSpace X] {inc : I → J → Prop} {s : I → I} {u : J → J} {j0 : J} (S : Sys inc s u j0) {N : X → I → J → ℝ} (hN : ∀ x, Sy inc s u (N x))
    (cN : ∀ i j, Continuous fun x => N x i j) {t : X → ℝ} (ct : Continuous t) (i : I) (j : J) : Continuous fun x => fl s j0 (t x) (N x) i j := by
  by_cases hi : s i = i
  · have : (fun x => fl s j0 (t x) (N x) i j) = fun x => N x i j := funext fun x => fl_neg (by rw [dl, hi, sub_self, zero_div])
    rw [this]; exact cN i j
  · have cd : ∀ j, Continuous fun x => dl s (N x) i j := fun j => ((cN i j).sub (cN (s i) j)).div_const 2
    have n0 : ∀ x, dl s (N x) i j0 ≠ 0 := fun x => by
      obtain ⟨ξ, ε, e, e0, -, -, x0, -⟩ := (hN x).coords S
      rw [e]; exact mul_ne_zero (x0 i hi) e0.ne
    have csg : Continuous fun x => sg (dl s (N x) i j0) := (cd j0).div (cd j0).abs fun x => abs_ne_zero.2 (n0 x)
    exact ((((cN i j).add (cN (s i) j)).div_const 2).add ((cd j).min continuous_const)).add (((cd j).max continuous_const).mul (Real.continuous_exp.comp (ct.mul csg)))

/-- **The closed embedding of `Fix(s) × ℝ`.** If some realization has a mirror for `s` with at least two vertices above it and at least two plus facets, then a closed embedding `F` of `Fix(s) × ℝ` in the space of classes has `F(k,0) = k` and `s F(k,t) = F(k,-t)`. Hand proof: the three parts of the header. Fidelity: not printed; it is stronger than the printed theorem. -/
theorem nTop : NTop := by
  intro V _ d v s hs w h n hv M ⟨⟨a, b, ab, ha, hb⟩, Z0', Z1', hZ, hZ0, hZ1⟩
  have s2 := mirror_invol w.2.1 M
  have := cls_t2 hv
  -- (1) the vertices and the facets off the mirror
  let Z0 : Fac v := ⟨Z0', (fac_real w Z0').1 hZ0.1⟩
  let Z1 : Fac v := ⟨Z1', (fac_real w Z1').1 hZ1.1⟩
  let u := uF hs s2
  have low : ∀ Z Z' : Fac v, PlusFacet w.1 h Z.1 → PlusFacet w.1 h Z'.1 → u Z ≠ Z' := fun Z Z' p p' q => by
    obtain ⟨i, hi, hp⟩ := p.2.2
    have : s i ∈ (u Z).1 := (mem_uF hs s2 Z _).2 (by rw [s2]; exact hi)
    rw [q] at this
    have := p'.2.1 _ this
    rw [M.ht] at this; linarith
  have mZ0 : u Z0 ≠ Z0 := low _ _ hZ0 hZ0
  have mZ1 : u Z1 ≠ Z1 := low _ _ hZ1 hZ1
  have Z01 : Z0 ≠ Z1 := fun q => hZ (congrArg Subtype.val q)
  have uZ01 : u Z0 ≠ Z1 := low _ _ hZ0 hZ1
  have uZ10 : u Z1 ≠ Z0 := low _ _ hZ1 hZ0
  have sn : ∀ i j, 0 < h (1, w.1 i) → 0 < h (1, w.1 j) → s i ≠ j := fun i j hi hj q => by
    rw [← q, M.ht] at hj; linarith
  have S : Sys (Inc v) s u Z0 := sys hv hs s2 mZ0
  have other : ∀ i, ∃ i1, s i1 ≠ i1 ∧ i ≠ i1 ∧ i ≠ s i1 ∧ s i ≠ i1 ∧ s i ≠ s i1 := fun i => by
    by_cases q : i = a ∨ i = s a
    · refine ⟨b, sn b b hb hb, ?_⟩
      have k1 := sn a b ha hb
      have k2 := sn b a hb ha
      rcases q with rfl | rfl
      · exact ⟨ab, k2.symm, k1, fun q => ab (s.injective q)⟩
      · rw [s2]; exact ⟨k1, fun q => ab (s.injective q), ab, k2.symm⟩
    · push Not at q
      exact ⟨a, sn a a ha ha, q.1, q.2, fun k => q.2 (by rw [← k, s2]), fun k => q.1 (s.injective k)⟩
  obtain ⟨i0, i1, i2⟩ : ∃ i0, Inc v i0 Z0 ∧ ¬ Inc v (s i0) Z0 := by
    obtain ⟨i, h1, h2⟩ := sepF Z0 (u Z0) mZ0.symm
    exact ⟨i, h1, fun q => h2 ((mem_uF hs s2 Z0 i).2 q)⟩
  -- (2) the map
  obtain ⟨C, m, cC, cm, hm, hC⟩ := exists_cof hv
  obtain ⟨n', cn, Cn, sym⟩ := exists_sym hC cm hm hs s2
  obtain ⟨r, j, z, hr, t1, t2⟩ := table w M
  let N : Fix hs → V → Fac v → ℝ := fun k i Z => (n' k).1 (i, Z)
  have Y : ∀ k, Sy (Inc v) s u (N k) := fun k => ⟨pp_iff.2 (n' k).2.1, sym k, rank_one hr t1 t2 hs s2 (n' k) (sym k)⟩
  let G : Fix hs × ℝ → MM v := fun p => ⟨fun q => fl s Z0 p.2 (N p.1) q.1 q.2, pp_iff.1 (fl_pat (Y p.1).pat s Z0 p.2), flow_rank hv hs s2 mZ0 (n' p.1) (Y p.1) p.2⟩
  have cG : Continuous G := by
    refine Continuous.subtype_mk (continuous_pi fun q => ?_) _
    exact fl_cont S (N := fun p : Fix hs × ℝ => N p.1) (fun p => Y p.1) (fun i Z => (continuous_apply (i, Z)).comp (continuous_subtype_val.comp (cn.comp continuous_fst))) continuous_snd q.1 q.2
  let F : Fix hs × ℝ → Cls v := fun p => C (G p)
  have cF : Continuous F := cC.comp cG
  have F0 : ∀ k, F (k, 0) = k.1 := fun k => by
    rw [← Cn k]
    refine congrArg C (Subtype.ext (funext fun q => ?_))
    exact congrFun (congrFun (fl_zero s Z0 (N k)) q.1) q.2
  have Fs : ∀ k t, act hs (F (k, t)) = F (k, -t) := fun k t => by
    obtain ⟨M', h1, h2⟩ := act_cof hC hs s2 (G (k, t))
    show act hs (C _) = C _
    rw [h2]
    refine congrArg C (Subtype.ext (funext fun q => ?_))
    rw [show q = (q.1, q.2) from rfl, h1]
    exact fl_act s2 (u := u) (j0 := Z0) (N := N k) (sym k) t q.1 q.2
  -- (3) injective
  have inj : Function.Injective F := by
    rintro ⟨k, t⟩ ⟨k', t'⟩ e
    obtain ⟨c, r', hc, hr', E⟩ := (same_iff hC _ _).1 e
    have E : ∀ i Z, fl s Z0 t' (N k') i Z = c i * r' Z * fl s Z0 t (N k) i Z := E
    have P := fl_pat (Y k').pat s Z0 t'
    have E1 : ∀ i Z, fl s Z0 t' (N k') i Z = (fun _ => (1:ℝ)) i * (fun _ => (1:ℝ)) Z * fl s Z0 t' (N k') i Z := fun i Z => by simp
    have cs : ∀ i, c (s i) = c i := fun i => by
      obtain ⟨i1, m1, o1, o2, o3, o4⟩ := other i
      obtain ⟨x, y, e1⟩ := row_rel S (Y k) t hc E i i1 m1
      obtain ⟨x', y', e2⟩ := row_rel S (Y k') t' (c := fun _ => 1) (r := fun _ => 1) (fun _ => one_pos) E1 i i1 m1
      have := quot_unique S.sepI P o3 o4 (inv_pos.2 (hc i)).ne' (inv_pos.2 one_pos).ne' e1 e2
      have p := (hc i).ne'
      have p' := (hc (s i)).ne'
      field_simp at this
      linarith
    have rs : r' (u Z0) = r' Z0 := by
      obtain ⟨x, y, e1⟩ := col_rel S (Y k) t hr' E Z0 Z1 mZ1
      obtain ⟨x', y', e2⟩ := col_rel S (Y k') t' (c := fun _ => 1) (r := fun _ => 1) (fun _ => one_pos) E1 Z0 Z1 mZ1
      have := quot_unique (M := fun Z i => fl s Z0 t' (N k') i Z) S.sepJ ⟨fun Z i => P.zero i Z, fun Z i => P.pos i Z⟩ uZ01 (fun q => Z01 (by rw [← uF_uF hs s2 Z0, ← uF_uF hs s2 Z1]; exact congrArg u q))
        (inv_pos.2 (hr' Z0)).ne' (inv_pos.2 one_pos).ne' e1 e2
      have p := (hr' Z0).ne'
      have p' := (hr' (u Z0)).ne'
      field_simp at this
      linarith
    have tt : t' = t := by
      have f1 := factor S (Y k) t hc hr' E i1 i2
      have f2 := factor S (Y k') t' (c := fun _ => 1) (r := fun _ => 1) (fun _ => one_pos) (fun _ => one_pos) E1 i1 i2
      rw [cs, rs, div_self (hc i0).ne', div_self (hr' Z0).ne'] at f1
      apply Real.exp_injective
      rw [f1, f2]; simp
    subst tt
    have q : fl s Z0 t' (N k') = fl s Z0 t' fun i Z => c i * r' Z * N k i Z := funext fun i => funext fun Z => by rw [E, fl_scale Z0 t' (N k) hc hr' cs]
    have q := fl_inj s2 Z0 t' q
    have : C (n' k) = C (n' k') := (same_iff hC _ _).2 ⟨c, r', hc, hr', fun i Z => congrFun (congrFun q i) Z⟩
    rw [Cn, Cn] at this
    exact Prod.ext (Subtype.ext this) rfl
  -- (4) proper
  have prop : IsProperMap F := by
    refine isProperMap_iff_ultrafilter.2 ⟨cF, fun 𝒰 x hx => ?_⟩
    have lim : Tendsto (fun p => m (F p)) 𝒰 (𝓝 (m x)) := (cm.tendsto x).comp hx
    have lim' : ∀ i Z, Tendsto (fun p => (m (F p)).1 (i, Z)) 𝒰 (𝓝 ((m x).1 (i, Z))) := fun i Z => (((continuous_apply (i, Z)).comp continuous_subtype_val).tendsto (m x)).comp lim
    have sc : ∀ p, ∃ (c : V → ℝ) (r' : Fac v → ℝ), (∀ i, 0 < c i) ∧ (∀ Z, 0 < r' Z) ∧ ∀ i Z, (m (F p)).1 (i, Z) = c i * r' Z * fl s Z0 p.2 (N p.1) i Z := fun p =>
      (same_iff hC (G p) (m (F p))).1 (hm _).symm
    choose c r' hc hr' E using sc
    have P : PP (Inc v) fun i Z => (m x).1 (i, Z) := pp_iff.2 (m x).2.1
    -- the limit of t
    obtain ⟨l, l0, hl⟩ : ∃ l, 0 < l ∧ Tendsto (fun p : Fix hs × ℝ => Real.exp p.2) 𝒰 (𝓝 l) := by
      obtain ⟨i3, m1, o1, o2, o3, o4⟩ := other i0
      choose x1 y1 e1 using fun p : Fix hs × ℝ => row_rel S (Y p.1) p.2 (hc p) (E p) i0 i3 m1
      choose x2 y2 e2 using fun p : Fix hs × ℝ => col_rel S (Y p.1) p.2 (hr' p) (E p) Z0 Z1 mZ1
      obtain ⟨ρ, ρ0, h1⟩ := quot_lim S.sepI 𝒰 (M := fun p i Z => (m (F p)).1 (i, Z)) P lim' o1 o2 o3 o4 m1.symm (fun p => inv_pos.2 (hc p i0)) (fun p => inv_pos.2 (hc p (s i0))) e1
      obtain ⟨ρ', ρ0', h2⟩ := quot_lim S.sepJ 𝒰 (M := fun p Z i => (m (F p)).1 (i, Z)) (M0 := fun Z i => (m x).1 (i, Z)) ⟨fun Z i => P.zero i Z, fun Z i => P.pos i Z⟩ (fun Z i => lim' i Z)
        Z01 (fun q => uZ10 q.symm) uZ01 (fun q => Z01 (by rw [← uF_uF hs s2 Z0, ← uF_uF hs s2 Z1]; exact congrArg u q)) mZ1.symm (fun p => inv_pos.2 (hr' p Z0)) (fun p => inv_pos.2 (hr' p (u Z0))) e2
      have p1 : 0 < (m x).1 (s i0, Z0) := P.pos _ _ i2
      have p2 : 0 < (m x).1 (i0, u Z0) := P.pos _ _ fun q => i2 ((mem_uF hs s2 Z0 i0).1 q)
      refine ⟨ρ * ρ'⁻¹ * ((m x).1 (s i0, Z0) / (m x).1 (i0, u Z0)), by positivity, ((h1.mul (h2.inv₀ ρ0'.ne')).mul ((lim' _ _).div (lim' _ _) p2.ne')).congr fun p => ?_⟩
      rw [factor S (Y p.1) p.2 (hc p) (hr' p) (E p) i1 i2]
      simp only [div_inv_eq_mul, Pi.div_apply]
      have := (hc p i0).ne'; have := (hc p (s i0)).ne'; have := (hr' p Z0).ne'; have := (hr' p (u Z0)).ne'
      field_simp
    have ht : Tendsto (fun p : Fix hs × ℝ => p.2) 𝒰 (𝓝 (Real.log l)) := by
      have := (Real.continuousAt_log l0.ne').tendsto.comp hl
      simpa [Function.comp_def] using this
    -- the limit of the symmetric matrix
    let K := 1 + Real.exp (|Real.log l| + 1)
    have K0 : 0 < K := by positivity
    have hK : ∀ᶠ p : Fix hs × ℝ in 𝒰, 1 + Real.exp |p.2| ≤ K := by
      have := ht.abs.eventually (gt_mem_nhds (lt_add_one |Real.log l|))
      exact this.mono fun p hp => by have := Real.exp_le_exp.2 (le_of_lt hp); simp only [K]; linarith
    let Q : Fix hs × ℝ → V × Fac v → ℝ := fun p q => c p q.1 * r' p q.2 * N p.1 q.1 q.2
    have Qb : ∀ᶠ p in 𝒰, ∀ q, (m (F p)).1 q ≤ K * Q p q ∧ Q p q ≤ K * (m (F p)).1 q := hK.mono fun p hp q => by
      obtain ⟨b1, b2⟩ := fl_bound (Y p.1).pat s Z0 p.2 q.1 q.2
      have f0 := (fl_pat (Y p.1).pat s Z0 p.2).nn q.1 q.2
      have n0 := (Y p.1).pat.nn q.1 q.2
      have cr : 0 < c p q.1 * r' p q.2 := mul_pos (hc p _) (hr' p _)
      have e : (m (F p)).1 q = c p q.1 * r' p q.2 * fl s Z0 p.2 (N p.1) q.1 q.2 := E p q.1 q.2
      rw [e]
      have b3 := b2.trans (mul_le_mul_of_nonneg_right hp n0)
      have b4 := b1.trans (mul_le_mul_of_nonneg_right hp f0)
      have b3 := mul_le_mul_of_nonneg_left b3 cr.le
      have b4 := mul_le_mul_of_nonneg_left b4 cr.le
      simp only [Q]
      constructor <;> linarith
    have Qm : ∀ p, Pos v (Q p) ∧ finrank ℝ (R (Q p)) ≤ d + 1 := fun p => by
      obtain ⟨w', hw'⟩ := PT4.G.cl_surj (C (n' p.1))
      refine ⟨⟨fun i Z hi => ?_, fun i Z hi => ?_⟩, slack_rank (slack_scale ((hC _ w').1 hw'.symm) (hc p) fun i Z => rfl)⟩
      · show _ * N p.1 i Z = 0
        rw [(Y p.1).pat.zero i Z hi, mul_zero]
      · exact mul_pos (mul_pos (hc p _) (hr' p _)) ((Y p.1).pat.pos i Z hi)
    have Ql : ∀ q, ∃ y, Tendsto (fun p => Q p q) 𝒰 (𝓝 y) := fun q => by
      have b1 : ∀ᶠ p in 𝒰, (m (F p)).1 q < (m x).1 q + 1 := (lim' q.1 q.2).eventually (gt_mem_nhds (lt_add_one _))
      refine ultra_lim 𝒰 _ (K := K * ((m x).1 q + 1)) ((Qb.and b1).mono fun p hp => ?_)
      rw [abs_of_nonneg ((Qm p).1.nn q.1 q.2)]
      exact (hp.1 q).2.trans (mul_le_mul_of_nonneg_left hp.2.le K0.le)
    choose Q0 hQ using Ql
    have Qp : Pos v Q0 := by
      refine ⟨fun i Z hi => ?_, fun i Z hi => ?_⟩
      · exact tendsto_nhds_unique (hQ (i, Z)) (tendsto_const_nhds.congr fun p => ((Qm p).1.zero i Z hi).symm)
      · have h1 : (m x).1 (i, Z) ≤ K * Q0 (i, Z) := le_of_tendsto_of_tendsto (lim' i Z) ((hQ (i, Z)).const_mul K) (Qb.mono fun p hp => (hp (i, Z)).1)
        exact (mul_pos_iff_of_pos_left K0).1 ((P.pos i Z hi).trans_le h1)
    have hQ' : Tendsto Q 𝒰 (𝓝 Q0) := tendsto_pi_nhds.2 hQ
    have Qr : finrank ℝ (R Q0) ≤ d + 1 := (rank_closed (v := v) (d + 1)).mem_of_tendsto hQ' (Eventually.of_forall fun p => (Qm p).2)
    let Q1 : MM v := ⟨Q0, Qp, Qr⟩
    have lQ : Tendsto (fun p => (⟨Q p, Qm p⟩ : MM v)) 𝒰 (𝓝 Q1) := tendsto_subtype_rng.2 hQ'
    have lk : Tendsto (fun p : Fix hs × ℝ => p.1.1) 𝒰 (𝓝 (C Q1)) := by
      refine ((cC.tendsto Q1).comp lQ).congr fun p => ?_
      show C _ = p.1.1
      rw [← Cn p.1, eq_comm]
      exact (same_iff hC _ _).2 ⟨c p, r' p, hc p, hr' p, fun i Z => rfl⟩
    have cl0 : IsClosed (Fix hs) := by
      have ca : Continuous (act hs) := by
        refine (PT4.Topo.cl_quot v).continuous_iff.2 ?_
        have cr : Continuous fun w : Real v => ren hs w := by
          have c0 : Continuous fun (w : Real v) (i : V) => w.1 (s i) := continuous_pi fun i => (continuous_apply (s i)).comp continuous_subtype_val
          exact c0.subtype_mk fun w => (ren hs w).2
        exact (PT4.Topo.cl_cont v).comp cr
      exact isClosed_eq ca continuous_id
    have k1 : C Q1 ∈ Fix hs := cl0.mem_of_tendsto lk (Eventually.of_forall fun p => p.1.2)
    have L : Tendsto (fun p : Fix hs × ℝ => p) 𝒰 (𝓝 (⟨C Q1, k1⟩, Real.log l)) := by
      rw [nhds_prod_eq]
      exact (tendsto_subtype_rng.2 lk).prodMk ht
    exact ⟨_, tendsto_nhds_unique ((cF.tendsto _).comp L) hx, L⟩
  exact ⟨F, IsClosedEmbedding.of_continuous_injective_isClosedMap cF inj prop.isClosedMap, F0, Fs⟩

/-- y ↦ y + f(y) n is a bijection if 1 + f(n) ≠ 0 -/
noncomputable def tv (f : Dual ℝ (Eh d)) (n : Eh d) (h : 1 + f n ≠ 0) : Eh d ≃ₗ[ℝ] Eh d :=
  { (LinearMap.id + f.smulRight n : Eh d →ₗ[ℝ] Eh d) with
    invFun := fun y => y - (f y / (1 + f n)) • n
    left_inv := fun y => by
      show (y + f y • n) - (f (y + f y • n) / (1 + f n)) • n = y
      have : f (y + f y • n) / (1 + f n) = f y := by rw [map_add, map_smul, smul_eq_mul]; field_simp
      rw [this]; module
    right_inv := fun y => by
      show (y - (f y / (1 + f n)) • n) + f (y - (f y / (1 + f n)) • n) • n = y
      have : f (y - (f y / (1 + f n)) • n) = f y / (1 + f n) := by rw [map_sub, map_smul, smul_eq_mul]; field_simp; ring
      rw [this]; module }

/-- The value of the map `y ↦ y + f(y) n`. -/
theorem tv_val (f : Dual ℝ (Eh d)) (n : Eh d) (h : 1 + f n ≠ 0) (y : Eh d) : tv f n h y = y + f y • n := rfl

/-- (a) a mirror induces an automorphism of the face lattice -/
theorem mirror_comb {V : Type} {d : ℕ} {w : V → Fin d → ℝ} (hw : IsPolytope w) {s : V ≃ V} {h : Dual ℝ (Eh d)} {n : Fin d → ℝ} (M : Mirror w s h n) : IsCombIso w w s := by
  have s2 := mirror_invol hw M
  have h1 : ∀ Y, IsFace w Y → IsFace w (s '' Y) := fun Y hY => by
    obtain ⟨g, g1, rfl⟩ := (PT4Fin.face_iff _ Y).1 hY
    have e1 : ∀ i, (g - (2 * g (0, n)) • h) (1, w i) = g (1, w (s i)) := fun i => by
      rw [M.val]; simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]; ring
    refine (PT4Fin.face_iff _ _).2 ⟨g - (2 * g (0, n)) • h, fun i => by rw [e1]; exact g1 _, ?_⟩
    ext i
    rw [mem_img s2]
    show g (1, w (s i)) = 0 ↔ (g - (2 * g (0, n)) • h) (1, w i) = 0
    rw [e1]
  exact fun Z => ⟨h1 Z, fun q => by have := h1 _ q; rwa [img_img s2] at this⟩

/-- (a) the class of a realization with a mirror for s is fixed -/
theorem mirror_fix {V : Type} {d : ℕ} {v : V → Fin d → ℝ} {s : V ≃ V} (hs : IsCombIso v v s) (w : Real v) {h : Dual ℝ (Eh d)} {n : Fin d → ℝ} (M : Mirror w.1 s h n) : cl w ∈ Fix hs := by
  have ne : 1 + (-(2:ℝ) • h) (0, n) ≠ 0 := by rw [LinearMap.smul_apply, M.unit]; norm_num
  refine PT4.G.cl_eq.2 ⟨tv (-(2:ℝ) • h) (0, n) ne, fun _ => 1, fun i => ⟨one_pos, ?_⟩⟩
  show tv _ _ _ (1, w.1 (s i)) = (1:ℝ) • ((1, w.1 i) : Eh d)
  have e : w.1 i = w.1 (s i) - (2 * h (1, w.1 (s i))) • n := by rw [← M.map, mirror_invol w.2.1 M]
  rw [tv_val, one_smul]
  conv_rhs => rw [e]
  refine Prod.ext (by simp) (funext fun m => ?_)
  simp; ring


end slack

end PT4.Fl

/-! ### The theorem in the words of the paper -/

namespace NamelessShapes.Reflections

open Set
open PU6 (IsPolytope IsFace IsCombIso IsProjIso)
open PT4Fin (Eh hom)
open PT4.G (Real Cls cl)
open PT4.GConv (Fac)
open PT4.MirC
open PT4.M4
open PT4.Grp (combAut)
open PL.N1 hiding IsAffineReflection

section mirror

variable {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ} (w : Real v) {s : V ≃ V} {h : Dual ℝ (Eh d)} {n : Fin d → ℝ} (M : Mirror w.1 s h n)
include M

/-- **The exceptions, first half.** Let `¬ NoExc`: there are not two vertices above the mirror, or there are not two plus facets. Then there is exactly one vertex above the mirror, or the vertices with height `≥ 0` are one facet. Hand proof: "The exceptions" in the header. -/
theorem one_or_facet (hv : IsPolytope v) (hN : ¬ PT4.Fl.NoExc w.1 h) : (∃! x, 0 < h (1, w.1 x)) ∨ PT4Fin.IsFacet w.1 {i | 0 ≤ h (1, w.1 i)} := by
  classical
  cases nonempty_fintype V
  obtain ⟨x, hx⟩ := exists_pos w M
  by_cases q : ∃ y, 0 < h (1, w.1 y) ∧ y ≠ x
  · obtain ⟨y, hy, hyx⟩ := q
    right
    have one : ∀ Z Z', Plus w.1 h Z → Plus w.1 h Z' → Z = Z' := fun Z Z' p p' => by
      by_contra e
      exact hN ⟨⟨x, y, hyx.symm, hx, hy⟩, Z, Z', e, ⟨p.facet, p.nonneg, p.off⟩, ⟨p'.facet, p'.nonneg, p'.off⟩⟩
    obtain ⟨A, hA, -⟩ := exists_plus w M hx
    have e : A = {i | 0 ≤ h (1, w.1 i)} := by
      refine Set.Subset.antisymm hA.nonneg fun b hb => ?_
      by_contra bA
      have hb : 0 ≤ h (1, w.1 b) := hb
      rcases hb.eq_or_lt with h0 | h0
      · -- a vertex in the mirror that is not in `A` would be on crossing facets only
        have sb : s b = b := fix_zero w M h0.symm
        obtain ⟨f, C, hf⟩ := cfg_of hv w
        have slope : ∀ Z : Fac v, f Z (hom w.1 b) = 0 → f Z (0, n) = 0 := fun Z hZ => by
          have bZ : b ∈ Z.1 := (hf b Z).1 hZ
          have wZ := (PT4.GConv.fac_real w Z.1).2 Z.2
          have mem : ∀ i, i ∈ Z.1 ↔ f Z (1, w.1 i) = 0 := fun i => (hf i Z).symm
          have nn : ∀ i, 0 ≤ f Z (1, w.1 i) := fun i => C.nn i Z
          rcases lt_trichotomy (f Z (0, n)) 0 with c | c | c
          · exfalso
            have p : ∀ i ∈ Z.1, 0 ≤ h (1, w.1 i) := fun i hi => by
              have := nn (s i); rw [M.val, (mem i).1 hi] at this; nlinarith
            obtain ⟨i, hi, i0⟩ := Short4.E.no_flat w M wZ
            exact bA (one A Z.1 hA ⟨wZ, p, i, hi, lt_of_le_of_ne (p i hi) i0.symm⟩ ▸ bZ)
          · exact c
          · exfalso
            have wZ' := M.facet w.2.1 wZ
            have p : ∀ i ∈ s ⁻¹' Z.1, 0 ≤ h (1, w.1 i) := fun i hi => by
              have := nn i
              have hi : s i ∈ Z.1 := hi
              have e := (mem (s i)).1 hi
              rw [M.val] at e; nlinarith
            obtain ⟨i, hi, i0⟩ := Short4.E.no_flat w M wZ'
            have bZ' : b ∈ s ⁻¹' Z.1 := by show s b ∈ Z.1; rw [sb]; exact bZ
            exact bA (one A _ hA ⟨wZ', p, i, hi, lt_of_le_of_ne (p i hi) i0.symm⟩ ▸ bZ')
        obtain ⟨c, hc⟩ := C.rkd b (0, n) slope
        have c0 : c = 0 := by have := congrArg Prod.fst hc; simpa using this.symm
        have : h ((0, n) : Eh d) = 0 := by rw [hc, c0, zero_smul, map_zero]
        rw [M.unit] at this; exact one_ne_zero this
      · obtain ⟨B, hB, hbB⟩ := exists_plus w M h0
        exact bA (one A B hA hB ▸ hbB)
    rw [← e]; exact hA.facet
  · push Not at q
    exact .inl ⟨x, hx, fun y hy => q y hy⟩

/-- **The exceptions, second half.** In the first case (ii) holds, in the second case (i). Hand proof: as `ends_sharp` in `ReflectionsCompact.lean`, part (1) of its hand proof, where the same two cases come from a compact component. -/
theorem ends_of (hE : (∃! x, 0 < h (1, w.1 x)) ∨ PT4Fin.IsFacet w.1 {i | 0 ≤ h (1, w.1 i)}) :
    (∃ A, PT4Fin.IsFacet w.1 A ∧ PT4Fin.IsFacet w.1 (s ⁻¹' A) ∧ s ⁻¹' A ≠ A ∧ A ∪ s ⁻¹' A = Set.univ ∧ ∀ Z, PT4Fin.IsFacet w.1 Z → Z ≠ A → Z ≠ s ⁻¹' A → s ⁻¹' Z = Z) ∨
      ∃ a, s a ≠ a ∧ (∀ Z, PT4Fin.IsFacet w.1 Z → a ∈ Z ∨ s a ∈ Z) ∧ ∀ b, b ≠ a → b ≠ s a → s b = b := by
  rcases hE with ⟨a, ha, ua⟩ | hA
  · right
    have ha : 0 < h (1, w.1 a) := ha
    have off : ∀ b, h (1, w.1 b) ≠ 0 → b = a ∨ b = s a := fun b hb => by
      rcases lt_or_gt_of_ne hb with k | k
      · right
        have : s b = a := ua _ (by show 0 < h (1, w.1 (s b)); rw [M.ht]; linarith)
        rw [← this, M.invol w.2.1]
      · exact .inl (ua b k)
    refine ⟨a, fun q => by have := M.ht a; rw [q] at this; linarith, fun Z hZ => ?_, fun b h1 h2 => fix_zero w M ?_⟩
    · obtain ⟨i, hi, h0⟩ := Short4.E.no_flat w M hZ
      rcases off i h0 with rfl | rfl
      exacts [.inl hi, .inr hi]
    · by_contra q; rcases off b q with e | e
      exacts [h1 e, h2 e]
  · left
    have hB := M.facet w.2.1 hA
    obtain ⟨u, hu⟩ := exists_pos w M
    refine ⟨_, hA, hB, fun e => ?_, Set.eq_univ_of_forall fun i => ?_, fun Z hZ h1 h2 => ?_⟩
    · have : u ∈ s ⁻¹' {i | 0 ≤ h (1, w.1 i)} := by rw [e]; exact hu.le
      have : 0 ≤ h (1, w.1 (s u)) := this
      rw [M.ht] at this; linarith
    · rcases le_total 0 (h (1, w.1 i)) with k | k
      · exact .inl k
      · exact .inr (by show 0 ≤ h (1, w.1 (s i)); rw [M.ht]; linarith)
    · obtain ⟨f, f1, f2⟩ := (PT4Fin.face_iff _ Z).1 hZ.1
      have mem : ∀ i, i ∈ Z ↔ f (1, w.1 i) = 0 := fun i => by rw [f2]; rfl
      rcases lt_trichotomy (f (0, n)) 0 with c | c | c
      · refine absurd ((hZ.2.2 _ hA.1 fun i hi => ?_).resolve_right hA.2.1).symm h1
        show 0 ≤ h (1, w.1 i)
        have := f1 (s i); rw [M.val, (mem i).1 hi] at this; nlinarith
      · ext i
        show s i ∈ Z ↔ i ∈ Z
        rw [mem, mem, M.val, c]; simp
      · refine absurd ((hZ.2.2 _ hB.1 fun i hi => ?_).resolve_right hB.2.1).symm h2
        show 0 ≤ h (1, w.1 (s i))
        have := f1 (s i); rw [M.val, (mem i).1 hi] at this
        rw [M.ht]; nlinarith

end mirror

section main

open NamelessShapes.Challenge (IsAffineReflection IsReflection IsRenamed IsEquivariant O point ShapeSpace Realization cls Aut IsFacet)

/-- The theorem in the words of the library. Hand proof: see the header; the line of `[w]` is `t ↦ F([w], t)`, and `{[w]} × ℝ` is closed in `Fix(s) × ℝ`. -/
theorem line_core (d : ℕ) (V : Type) [Finite V] (v : V → Fin d → ℝ) (hv : IsPolytope v) (w : Real v) (T : (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ)) (hT : IsAffineReflection T)
    (hs : T '' Set.range w.1 = Set.range w.1) :
    ∃! s : Equiv.Perm V, (∀ a, T (w.1 a) = w.1 (s a)) ∧ s ∈ combAut v ∧ (((∃ A, PT4Fin.IsFacet v A ∧ PT4Fin.IsFacet v (s '' A) ∧ s '' A ≠ A ∧ A ∪ s '' A = Set.univ ∧ ∀ Z, PT4Fin.IsFacet v Z → Z ≠ A → Z ≠ s '' A → s '' Z = Z) ∨
        ∃ a, s a ≠ a ∧ (∀ Z, PT4Fin.IsFacet v Z → a ∈ Z ∨ s a ∈ Z) ∧ ∀ b, b ≠ a → b ≠ s a → s b = b) ∨
      ∃ c : ℝ → Cls v, Topology.IsClosedEmbedding c ∧ c 0 = cl w ∧ ∀ t (x x' : Real v), cl x = c t → IsRenamed s x x' → cl x' = c (-t)) := by
  have inj : Function.Injective w.1 := w.2.1.2.injective
  have ex : ∀ i, ∃ j, T (w.1 i) = w.1 j := fun a => by
    have : T (w.1 a) ∈ Set.range w.1 := by rw [← hs]; exact ⟨_, ⟨a, rfl⟩, rfl⟩
    obtain ⟨b, hb⟩ := this; exact ⟨b, hb.symm⟩
  obtain ⟨b, a, n, h1, h2⟩ := affRefl_of hT
  let f : Dual ℝ (Eh d) := b • LinearMap.fst ℝ ℝ (Fin d → ℝ) + (∑ k, a k • LinearMap.proj k) ∘ₗ LinearMap.snd ℝ ℝ (Fin d → ℝ)
  have fv : ∀ c x, f (c, x) = b * c + ∑ k, a k * x k := fun c x => by
    show b * c + (∑ k, a k • (LinearMap.proj k : (Fin d → ℝ) →ₗ[ℝ] ℝ)) x = _
    simp
  have hR : IsRefl T f := (reflection_iff _ _).2 ⟨n, by rw [fv, h1]; ring, fun x => by rw [h2, fv, mul_one]⟩
  obtain ⟨s, m, M, sT⟩ := mirror_of_map w.2.1 hR ex
  have fw : ∀ Z, IsFace v Z ↔ IsFace w.1 Z := fun Z => by have := w.2.2 Z; simpa using this
  have ff := PT4.Syd.comb_facet fw
  have im : ∀ Z : Set V, s '' Z = s ⁻¹' Z := fun Z => Set.ext fun i => ⟨by rintro ⟨j, hj, rfl⟩; show s (s j) ∈ Z; rwa [M.invol w.2.1], fun h => ⟨_, h, M.invol w.2.1 i⟩⟩
  have sA : s ∈ combAut v := PT4.Cor.aut_of_proj (PT4.Syd.proj_aff w.2.1 T s fun a => (sT a).symm)
  refine ⟨s, ⟨fun a => (sT a).symm, sA, ?_⟩, fun τ hτ => Equiv.ext fun a => inj ((hτ.1 a).symm.trans (sT a).symm)⟩
  by_cases hN : PT4.Fl.NoExc w.1 f
  · right
    have hs' : IsCombIso v v s := sA
    obtain ⟨F, F1, F2, F3⟩ := PT4.Fl.nTop V d v s hs' w f m hv M hN
    let k : PT4.Fl.Fix hs' := ⟨cl w, PT4.Fl.mirror_fix hs' w M⟩
    have := PT4.Fl.cls_t2 hv
    have e1 : Topology.IsClosedEmbedding fun t : ℝ => (k, t) := by
      refine Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap (by fun_prop) (fun a b q => congrArg Prod.snd q) fun Z hZ => ?_
      have : (fun t : ℝ => (k, t)) '' Z = {k} ×ˢ Z := by ext ⟨a, b⟩; constructor
                                                         · rintro ⟨t, ht, q⟩; cases q; exact ⟨rfl, ht⟩
                                                         · rintro ⟨rfl, hb⟩; exact ⟨b, hb, rfl⟩
      rw [this]; exact isClosed_singleton.prod hZ
    refine ⟨fun t => F (k, t), F1.comp e1, F2 k, fun t x x' hx hr => ?_⟩
    have hx : cl x = F (k, t) := hx
    show cl x' = F (k, -t)
    rw [← F3, ← hx, PT4.Fl.act_cl]
    refine congrArg cl (Subtype.ext (funext fun i => ?_))
    have := hr (s i); rw [M.invol w.2.1] at this; exact this
  · left
    have E := ends_of w M (one_or_facet w M hv hN)
    simp only [← ff, ← im] at E
    exact E

/-- The two exceptional kinds of automorphisms, (i) and (ii) of Theorem 8.1. -/
def IsExchange {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (s : Equiv.Perm V) : Prop :=
  (∃ A, IsFacet v A ∧ IsFacet v (s '' A) ∧ s '' A ≠ A ∧ A ∪ s '' A = Set.univ ∧ ∀ Z, IsFacet v Z → Z ≠ A → Z ≠ s '' A → s '' Z = Z) ∨
    ∃ a, s a ≠ a ∧ (∀ Z, IsFacet v Z → a ∈ Z ∨ s a ∈ Z) ∧ ∀ b, b ≠ a → b ≠ s a → s b = b

/-- **A line of shapes that the mirror reverses.** Words: "Let `P` be a `d`-polytope, `d ≥ 1`, let `T` be an affine reflection that takes the set of vertices of a realization `w` of `P` onto itself, and let `s ∈ Aut(P)` be the automorphism with `T(w_a) = w_(s(a))`. Then (i) or (ii) of Theorem 8.1 holds for `s`, or there is a homeomorphism `c` from `ℝ` onto a closed subset of `M(P)` with `c(0) = [w]` and `s c(t) = c(-t)` for all `t`."
Hand proof: see the header.
Fidelity: SAME. `x` and `x'` are realizations with `[x] = c(t)` and `x' = s x`; the conclusion is `[x'] = c(-t)`. -/
theorem reversed_line (d : ℕ) (V : Type) [Finite V] (v : V → Fin d → ℝ) (hv : Challenge.IsPolytope v) (w : Realization v) (T : (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ)) (hT : IsAffineReflection T)
    (hs : T '' Set.range w.1 = Set.range w.1) :
    ∃! s : Equiv.Perm V, (∀ a, T (w.1 a) = w.1 (s a)) ∧ s ∈ Aut v ∧ (IsExchange v s ∨
      ∃ c : ℝ → ShapeSpace v, Topology.IsClosedEmbedding c ∧ c 0 = cls w ∧ ∀ t (x x' : Realization v), cls x = c t → IsRenamed s x x' → cls x' = c (-t)) :=
  line_core d V v hv w T hT hs

/-- **The same in the space `S`.** Words: "Let a finite group `G ⊂ O(d)` act on `S`, let a reflection `g ∈ G` fix a point `y` of `S`, and let `P`, `s`, `Θ`, `W` have the properties (i) and (ii) of Theorem D. Then (i) or (ii) of Theorem 8.1 holds for `s(g)`, or there is a homeomorphism `c` from `ℝ` onto a closed subset of `S` with `c(0) = y` and `g c(t) = c(-t)` for all `t`. In the last case `y` is the only point of `c(ℝ)` that `g` fixes."
Hand proof: by (ii) of Theorem D the reflection `g` permutes the vertices of `W(y)` by `s(g)`. Apply `reversed_line` to `W(y)` and compose the line with `Θ`. If `g` fixes `c(t)`, then `c(-t) = c(t)`, so `t = 0`.
Fidelity: SAME as Corollary 8.14, with more general hypotheses: `S` is any topological space, `G` need not be finite, and `ρ` need not be injective. -/
theorem reversed_line_equivariant {G : Type} [Group G] {d : ℕ} (ρ : G →* O d) {S : Type} [TopologicalSpace S] [MulAction G S] {V : Type} [Finite V] (v : V → Fin d → ℝ)
    (hv : IsPolytope v) (s : G ≃* Aut v) (Θ : ShapeSpace v ≃ₜ S) (W : S → Realization v) (H : IsEquivariant ρ v s Θ W) (g : G) (hg : IsReflection (ρ g)) (y : S) (hy : g • y = y) :
    IsExchange v (s g : Equiv.Perm V) ∨ ∃ c : ℝ → S, Topology.IsClosedEmbedding c ∧ c 0 = y ∧ (∀ t, g • c t = c (-t)) ∧ ∀ t, g • c t = c t → c t = y := by
  have pi : Function.Injective (point (d := d)) := (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.injective
  have mv : ∀ a, coordMap (ρ g) ((W y).1 a) = (W y).1 ((s g : Equiv.Perm V) a) := fun a => pi (by
    rw [coordMap_point, H.isometry g y a, hy])
  obtain ⟨σ, ⟨h1, -, h3⟩, -⟩ := reversed_line d V v hv (W y) (coordMap (ρ g)) (coordMap_reflection hg) (by
    ext x; constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨_, (mv a).symm⟩
    · rintro ⟨a, rfl⟩; exact ⟨_, ⟨(s g : Equiv.Perm V).symm a, rfl⟩, by rw [mv, Equiv.apply_symm_apply]⟩)
  have e : σ = (s g : Equiv.Perm V) := Equiv.ext fun a => (W y).2.1.2.injective ((h1 a).symm.trans (mv a))
  subst e
  refine h3.imp id ?_
  rintro ⟨c, c1, c2, c3⟩
  have r : ∀ t, g • Θ (c t) = Θ (c (-t)) := fun t => by
    obtain ⟨x, hx⟩ : ∃ x : Realization v, cls x = c t := PT4.G.cl_surj (c t)
    obtain ⟨x', hx', -⟩ := NamelessShapes.Solution.exists_renamed (s g) x
    have := H.equivariant g x x' hx'
    rw [c3 t x x' hx hx', hx] at this
    exact this.symm
  have z : Θ (c 0) = y := by rw [c2, H.inClass, Homeomorph.apply_symm_apply]
  refine ⟨fun t => Θ (c t), Θ.isClosedEmbedding.comp c1, z, r, fun t ht => ?_⟩
  have q : c (-t) = c t := Θ.injective ((r t).symm.trans ht)
  have t0 : t = 0 := by have := c1.injective q; linarith
  show Θ (c t) = y
  rw [t0]; exact z

end main

end NamelessShapes.Reflections
