/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.StretchingPath
public import Library.Restriction.Defs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Figure 16: one-sided stretching of a pentagon

=== HAND PROOF
Printed (caption of Figure 16): "One-sided stretching of a pentagon that is symmetric with respect to the dotted line. The part below the line is stretched by the factor λ. The faces do not change. The edge C is a crossing facet, and A, s(A) are a plus and a minus facet. For λ→∞ the classes of the pentagons w^λ leave each compact subset of the shape space with names."

The vertices of the pentagon in the figure are, with the names 0, ..., 4: (-1.4,0), (-0.5,0.9), (1,0.6), (1,-0.6), (-0.5,-0.9). The line is x_2 = 0.
1. `edges`. The five edges of the pentagon are {0,1}, {1,2}, {2,3}, {3,4}, {4,0}. For each of them there is a form that is 0 at the two vertices and positive at the other three. So each vertex is a face, being the common part of two edges, and the points 0, 1, 4 are not on a line. So the points are the vertices of a polygon.
2. `facet_two`. A facet has at most two vertices, since no three of the points are on a line. This is a check of the 10 triples. Each edge is a facet, since a larger proper face would have three vertices.
3. `not_special`. T(x_1, x_2) = (x_1, -x_2) takes the vertices to the vertices with s = (1 4)(2 3). Alternative (i) of Theorem E would give a facet A such that each vertex is in A or in s(A). Then A contains 0, one of 1, 4 and one of 2, 3, so three vertices, against 2. Alternative (ii) would give a vertex a with s(a) ≠ a such that each facet contains a or s(a). For a = 1, 4 the facet {2,3} contradicts this, and for a = 2, 3 the facet {0,1}.
4. `pentagon`. By `stretching_path` the stretching of one side of the line, for λ ≥ 1, is a continuous path of realizations whose classes leave each compact set, since (i) and (ii) are false. If the stretched side is the side below the line, then this is w^λ. If it is the side above the line, then w^λ is the image of this path under T with the names changed by s. The change of the names by s is a continuous involution of the shape space with names, and it takes compact sets to compact sets. So the claim holds for w^λ also.

=== FIDELITY
See the statement `pentagon`. "The faces do not change": w^λ is a realization of the pentagon with the same names. "crossing facet": C = {2,3} has a vertex above and a vertex below the line. "plus and minus facet": A = {1,2} is on the closed side above the line and not on the line, and s(A) = {4,3} below it. "leave each compact subset": for each compact K there is an L such that the class of w^λ is not in K for all λ ≥ L.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the text of the paper.
* `pentagon` SAME as Figure 16 with its caption.
-/

open Set Module

namespace NamelessShapes.Remarks

open NamelessShapes.Challenge

/-- The pentagon of Figure 16, with the part below the line `x₂ = 0` stretched by the factor `l`. -/
noncomputable def pent (l : ℝ) : Fin 5 → Fin 2 → ℝ := ![![-1.4, 0], ![-0.5, 0.9], ![1, 0.6], ![1, -0.6 * l], ![-0.5, -0.9 * l]]

/-- The reflection in the dotted line. -/
noncomputable def flip2 : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := LinearMap.pi ![LinearMap.proj 0, -LinearMap.proj 1]

/-- The permutation of the names: `1 ↔ 4`, `2 ↔ 3`. -/
def swap5 : Equiv.Perm (Fin 5) := Equiv.swap 1 4 * Equiv.swap 2 3

theorem flip2_apply (x : Fin 2 → ℝ) : flip2 x = ![x 0, -x 1] := by
  funext k; fin_cases k <;> rfl

theorem flip2_reflection : IsAffineReflection flip2.toAffineMap := by
  refine ⟨fun h => ?_, fun x => ?_, 0, ![0, 1], fun h => ?_, fun x hx => ?_⟩
  · have h1 : flip2 ![0, 1] 1 = (![0, 1] : Fin 2 → ℝ) 1 := congrFun (congrArg (fun T : (Fin 2 → ℝ) →ᵃ[ℝ] (Fin 2 → ℝ) => T ![0, 1]) h) 1
    rw [flip2_apply] at h1; norm_num at h1
  · show flip2 (flip2 x) = x
    rw [flip2_apply, flip2_apply]; funext k; fin_cases k <;> simp
  · have := congrFun h 1; norm_num at this
  · have h1 : x 1 = 0 := by simpa [Fin.sum_univ_two] using hx
    show flip2 x = x
    rw [flip2_apply]; funext k; fin_cases k <;> simp [h1]

theorem flip2_pent (a : Fin 5) : flip2 (pent 1 a) = pent 1 (swap5 a) := by
  rw [flip2_apply]; funext k
  have e : swap5 0 = 0 ∧ swap5 1 = 4 ∧ swap5 2 = 3 ∧ swap5 3 = 2 ∧ swap5 4 = 1 := by decide
  obtain ⟨e0, e1, e2, e3, e4⟩ := e
  fin_cases a <;> fin_cases k <;> simp [pent, e0, e1, e2, e3, e4]

/-- a form with its zeros gives a face -/
theorem face5 {l b c d : ℝ} {Z : Set (Fin 5)} (h : ∀ i, 0 ≤ b + (c * pent l i 0 + d * pent l i 1)) (hZ : ∀ i, i ∈ Z ↔ b + (c * pent l i 0 + d * pent l i 1) = 0) : Challenge.IsFace (pent l) Z :=
  ⟨b, ![c, d], fun i => by rw [Fin.sum_univ_two]; exact h i, Set.ext fun i => by
    rw [hZ]; show _ ↔ b + ∑ k, (![c, d] : Fin 2 → ℝ) k * pent l i k = 0
    rw [Fin.sum_univ_two]; rfl⟩

/-- The five edges are faces, for each factor `l > 0`. -/
theorem edges {l : ℝ} (l0 : 0 < l) : Challenge.IsFace (pent l) {0, 1} ∧ Challenge.IsFace (pent l) {1, 2} ∧ Challenge.IsFace (pent l) {2, 3} ∧ Challenge.IsFace (pent l) {3, 4} ∧ Challenge.IsFace (pent l) {4, 0} := by
  refine ⟨face5 (b := 1.4) (c := 1) (d := -1) ?_ ?_, face5 (b := 0.8) (c := -0.2) (d := -1) ?_ ?_, face5 (b := 1) (c := -1) (d := 0) ?_ ?_, face5 (b := 0.8 * l) (c := -(0.2 * l)) (d := 1) ?_ ?_, face5 (b := 1.4 * l) (c := l) (d := 1) ?_ ?_⟩ <;>
    intro i <;> fin_cases i <;> simp [pent] <;> nlinarith

/-- Two forms: a common part of two faces is a face. -/
theorem face_inter {U : Type} {d : ℕ} {v : U → Fin d → ℝ} {Z Z' : Set U} (h : Challenge.IsFace v Z) (h' : Challenge.IsFace v Z') : Challenge.IsFace v (Z ∩ Z') := by
  obtain ⟨b, a, h1, rfl⟩ := h
  obtain ⟨b', a', h1', rfl⟩ := h'
  have e : ∀ i, (b + b') + ∑ k, (a k + a' k) * v i k = (b + ∑ k, a k * v i k) + (b' + ∑ k, a' k * v i k) := fun i => by
    simp only [add_mul, Finset.sum_add_distrib]; ring
  refine ⟨b + b', fun k => a k + a' k, fun i => by rw [e]; exact add_nonneg (h1 i) (h1' i), Set.ext fun i => ?_⟩
  show _ ↔ (b + b') + ∑ k, (a k + a' k) * v i k = 0
  rw [e, add_eq_zero_iff_of_nonneg (h1 i) (h1' i)]; rfl

theorem pent_poly {l : ℝ} (l0 : 0 < l) : Challenge.IsPolytope (pent l) := by
  obtain ⟨e0, e1, e2, e3, e4⟩ := edges l0
  refine ⟨?_, PT4Fin.convexIndependent_of_faces _ fun j => ?_⟩
  · refine PT4Fin.affine_of_span _ ?_
    by_contra hne
    obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    have h : ∀ i, f (1, pent l i) = 0 := fun i => hle (Submodule.subset_span ⟨i, rfl⟩)
    have e : ∀ x : Fin 2 → ℝ, ((1, x) : PT4Fin.Eh 2) = (1, 0) + x 0 • (0, ![1, 0]) + x 1 • (0, ![0, 1]) := fun x => Prod.ext (by simp) (by funext k; fin_cases k <;> simp)
    have v : ∀ i, f (1, 0) + pent l i 0 * f (0, ![1, 0]) + pent l i 1 * f (0, ![0, 1]) = 0 := fun i => by
      have h := h i
      rw [e (pent l i), map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h; exact h
    have h0 := v 0
    have h1 := v 1
    have h2 := v 2
    simp [pent] at h0 h1 h2
    have a1 : f (0, ![0, 1]) = 0 := by linarith
    have a2 : f (0, ![1, 0]) = 0 := by linarith
    have a3 : f (1, 0) = 0 := by linarith
    apply hf
    refine LinearMap.ext fun ⟨t, x⟩ => ?_
    have : ((t, x) : PT4Fin.Eh 2) = t • (1, 0) + x 0 • (0, ![1, 0]) + x 1 • (0, ![0, 1]) := Prod.ext (by simp) (by funext k; fin_cases k <;> simp)
    rw [this, map_add, map_add, map_smul, map_smul, map_smul, a1, a2, a3]; simp
  · have key : ∀ Z Z' : Set (Fin 5), Challenge.IsFace (pent l) Z → Challenge.IsFace (pent l) Z' → Z ∩ Z' = {j} → Challenge.IsFace (pent l) {j} := fun Z Z' h h' e => e ▸ face_inter h h'
    fin_cases j
    · exact key _ _ e4 e0 (by ext i; fin_cases i <;> simp)
    · exact key _ _ e0 e1 (by ext i; fin_cases i <;> simp)
    · exact key _ _ e1 e2 (by ext i; fin_cases i <;> simp)
    · exact key _ _ e2 e3 (by ext i; fin_cases i <;> simp)
    · exact key _ _ e3 e4 (by ext i; fin_cases i <;> simp)

/-- A face with three vertices is the whole pentagon: no three of the points are on a line. -/
theorem three_all {Z : Set (Fin 5)} (h : Challenge.IsFace (pent 1) Z) {i j k : Fin 5} (hij : i < j) (hjk : j < k) (hi : i ∈ Z) (hj : j ∈ Z) (hk : k ∈ Z) : Z = univ := by
  obtain ⟨b, a, -, rfl⟩ := h
  have hi : b + ∑ t, a t * pent 1 i t = 0 := hi
  have hj : b + ∑ t, a t * pent 1 j t = 0 := hj
  have hk : b + ∑ t, a t * pent 1 k t = 0 := hk
  rw [Fin.sum_univ_two] at hi hj hk
  have z : a 0 = 0 ∧ a 1 = 0 ∧ b = 0 := by
    fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
    all_goals fin_cases k <;> try exact absurd hjk (by decide)
    all_goals
      simp [pent] at hi hj hk
      refine ⟨by linarith, by linarith, by linarith⟩
  refine Set.eq_univ_of_forall fun t => ?_
  show b + ∑ s, a s * pent 1 t s = 0
  rw [Fin.sum_univ_two, z.1, z.2.1, z.2.2]; ring

/-- An edge is a facet. -/
theorem edge_facet {i j : Fin 5} (hij : i ≠ j) (h : Challenge.IsFace (pent 1) {i, j}) : Challenge.IsFacet (pent 1) {i, j} := by
  refine ⟨h, fun q => ?_, fun Z hZ sub => ?_⟩
  · have : ∀ i j : Fin 5, ∃ k, k ≠ i ∧ k ≠ j := by decide
    obtain ⟨k, h1, h2⟩ := this i j
    have : k ∈ ({i, j} : Set (Fin 5)) := by rw [q]; trivial
    rcases this with h | h
    exacts [h1 h, h2 h]
  · by_cases q : Z = {i, j}
    · exact Or.inl q
    · right
      obtain ⟨k, hk, hk'⟩ : ∃ k ∈ Z, k ∉ ({i, j} : Set (Fin 5)) := by
        by_contra r; push Not at r; exact q (Subset.antisymm r sub)
      have h1 : k ≠ i := fun e => hk' (Or.inl e)
      have h2 : k ≠ j := fun e => hk' (Or.inr e)
      have hi : i ∈ Z := sub (Or.inl rfl)
      have hj : j ∈ Z := sub (Or.inr rfl)
      rcases lt_trichotomy i j with a | a | a <;> rcases lt_trichotomy j k with b | b | b <;> rcases lt_trichotomy i k with c | c | c <;>
        first
          | exact absurd a hij
          | exact absurd b.symm h2
          | exact absurd c.symm h1
          | exact three_all hZ a b hi hj hk
          | exact three_all hZ c b hi hk hj
          | exact three_all hZ c a hk hi hj
          | exact three_all hZ a c hj hi hk
          | exact three_all hZ b c hj hk hi
          | exact three_all hZ b a hk hj hi

/-- Neither alternative of Theorem E holds for the pentagon and its reflection. -/
theorem not_special : ¬ (∃ A, Challenge.IsFacet (pent 1) A ∧ Challenge.IsFacet (pent 1) (swap5 '' A) ∧ swap5 '' A ≠ A ∧ A ∪ swap5 '' A = univ) ∧ ¬ ∃ a, swap5 a ≠ a ∧ ∀ Z, Challenge.IsFacet (pent 1) Z → a ∈ Z ∨ swap5 a ∈ Z := by
  obtain ⟨e0, e1, e2, e3, e4⟩ := edges one_pos
  constructor
  · rintro ⟨A, hA, -, -, h⟩
    -- `0` is in `A`, and one vertex of each pair
    have c : ∀ a, a ∈ A ∨ swap5 a ∈ A := fun a => by
      have : a ∈ A ∪ swap5 '' A := by rw [h]; trivial
      rcases this with h | ⟨b, hb, rfl⟩
      · exact Or.inl h
      · right; have : ∀ b, swap5 (swap5 b) = b := by decide
        rw [this]; exact hb
    have c0 : (0 : Fin 5) ∈ A := by have := c 0; rwa [show swap5 0 = 0 by decide, or_self] at this
    have c1 : (1 : Fin 5) ∈ A ∨ (4 : Fin 5) ∈ A := by have := c 1; rwa [show swap5 1 = 4 by decide] at this
    have c2 : (2 : Fin 5) ∈ A ∨ (3 : Fin 5) ∈ A := by have := c 2; rwa [show swap5 2 = 3 by decide] at this
    refine hA.2.1 ?_
    rcases c1 with h1 | h1 <;> rcases c2 with h2 | h2
    · exact three_all hA.1 (by decide) (by decide) c0 h1 h2
    · exact three_all hA.1 (by decide) (by decide) c0 h1 h2
    · exact three_all hA.1 (by decide) (by decide) c0 h2 h1
    · exact three_all hA.1 (by decide) (by decide) c0 h2 h1
  · rintro ⟨a, ha, h⟩
    have h1 := h _ (edge_facet (by decide) e0)
    have h2 := h _ (edge_facet (by decide) e2)
    have e : swap5 0 = 0 ∧ swap5 1 = 4 ∧ swap5 2 = 3 ∧ swap5 3 = 2 ∧ swap5 4 = 1 := by decide
    obtain ⟨s0, s1, s2, s3, s4⟩ := e
    fin_cases a <;> simp [s0, s1, s2, s3, s4] at ha h1 h2

/-- The stretched part is the part below the line. -/
theorem below (l : ℝ) (i : Fin 5) : pent l i = if 0 ≤ pent 1 i 1 then pent 1 i else ![pent 1 i 0, l * pent 1 i 1] := by
  fin_cases i <;> simp [pent] <;> norm_num <;> ring_nf

/-- **Figure 16.** The pentagon `w` with the vertices `(-1.4, 0), (-0.5, 0.9), (1, 0.6), (1, -0.6), (-0.5, -0.9)`, named `0, …, 4`, is symmetric with respect to the line `x₂ = 0`. The facet `A = {1, 2}` is above the line, its image
`s(A) = {3, 4}` is a facet below the line, and the facet `C = {2, 3}` has a vertex on each side. For `l ≥ 1` the polygon `w^l`, in which the part below the line is stretched by the factor `l`, is a realization of the pentagon with the same names,
so the faces do not change; it depends continuously on `l`; and for each compact subset `K` of the shape space with names the class of `w^l` is not in `K` for all large `l`. -/
theorem pentagon : Challenge.IsPolytope (pent 1) ∧
    (IsAffineReflection flip2.toAffineMap ∧ (∀ x, flip2 x = x ↔ x 1 = 0) ∧ (∀ i, flip2 (pent 1 i) = pent 1 (swap5 i)) ∧ swap5 ∈ Aut (pent 1)) ∧
    (Challenge.IsFacet (pent 1) {1, 2} ∧ (∀ i ∈ ({1, 2} : Set (Fin 5)), 0 < pent 1 i 1)) ∧
    (swap5 '' {1, 2} = {3, 4} ∧ Challenge.IsFacet (pent 1) {3, 4} ∧ ∀ i ∈ ({3, 4} : Set (Fin 5)), pent 1 i 1 < 0) ∧
    (Challenge.IsFacet (pent 1) {2, 3} ∧ 0 < pent 1 2 1 ∧ pent 1 3 1 < 0) ∧
    (∀ l i, pent l i = if 0 ≤ pent 1 i 1 then pent 1 i else ![pent 1 i 0, l * pent 1 i 1]) ∧
    ∃ W : Ici (1 : ℝ) → Realization (pent 1), (∀ l, (W l).1 = pent l) ∧ Continuous W ∧ ∀ K : Set (ShapeSpace (pent 1)), IsCompact K → ∃ L : ℝ, ∀ l : Ici (1 : ℝ), L ≤ l → cls (W l) ∉ K := by
  classical
  obtain ⟨e0, e1, e2, e3, e4⟩ := edges one_pos
  have hP := pent_poly one_pos
  have fixed : ∀ x : Fin 2 → ℝ, flip2 x = x ↔ x 1 = 0 := fun x => by
    rw [flip2_apply]
    constructor
    · intro h; have : -x 1 = x 1 := congrFun h 1; linarith
    · intro h; funext k; fin_cases k <;> simp [h]
  have ss : ∀ i, swap5 (swap5 i) = i := by decide
  have inj : Function.Injective (pent 1) := hP.2.injective
  let w : Realization (pent 1) := ⟨pent 1, hP, fun Z => by simp⟩
  have hs : flip2.toAffineMap '' range w.1 = range w.1 := by
    ext x; constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨swap5 i, (flip2_pent i).symm⟩
    · rintro ⟨i, rfl⟩; exact ⟨_, ⟨swap5 i, rfl⟩, (flip2_pent _).trans (congrArg (pent 1) (ss i))⟩
  obtain ⟨s, s1, s2, b, a, W, a0, a1, W1, -, cW, -, W2⟩ := stretching_path hP w flip2.toAffineMap flip2_reflection hs
  have es : s = swap5 := Equiv.ext fun i => inj ((s1 i).symm.trans (flip2_pent i))
  subst es
  have far := (W2.resolve_left not_special.1).resolve_left not_special.2
  -- the form is a multiple of the height
  have a00 : a 0 = 0 ∧ b = 0 := by
    have key : ∀ x : Fin 2 → ℝ, b + (a 0 * x 0 + a 1 * x 1) = 0 → x 1 = 0 := fun x hx => (fixed x).1 (a1 x (by rw [Fin.sum_univ_two]; exact hx))
    have h0 : a 0 = 0 := by
      by_contra q
      have := key ![-(b + a 1) / a 0, 1] (by simp; field_simp; ring)
      simp at this
    have h1 : a 1 ≠ 0 := fun q => a0 (by funext k; fin_cases k; exacts [h0, q])
    have := key ![0, -b / a 1] (by simp; field_simp; ring)
    simp at this
    exact ⟨h0, this.resolve_right h1⟩
  have a10 : a 1 ≠ 0 := fun q => a0 (by funext k; fin_cases k; exacts [a00.1, q])
  have fv : ∀ i, b + ∑ k, a k * w.1 i k = a 1 * pent 1 i 1 := fun i => by rw [Fin.sum_univ_two, a00.1, a00.2]; show 0 + (0 * _ + _) = _; ring
  have hW : ∀ l i, (W l).1 i = if 0 ≤ a 1 * pent 1 i 1 then pent 1 i else ![pent 1 i 0, l * pent 1 i 1] := fun l i => by
    rw [W1, fv]
    refine ite_congr rfl (fun _ => rfl) fun _ => ?_
    show pent 1 i + (((l : ℝ) - 1) / 2) • (pent 1 i - flip2 (pent 1 i)) = _
    rw [flip2_apply]
    funext k; fin_cases k
    · show pent 1 i 0 + (((l : ℝ) - 1) / 2) * (pent 1 i 0 - pent 1 i 0) = pent 1 i 0; ring
    · show pent 1 i 1 + (((l : ℝ) - 1) / 2) * (pent 1 i 1 - -pent 1 i 1) = l * pent 1 i 1; ring
  have edge12 : swap5 '' {1, 2} = {3, 4} := by
    rw [image_pair, show swap5 1 = 4 by decide, show swap5 2 = 3 by decide, pair_comm]
  refine ⟨hP, ⟨flip2_reflection, fixed, flip2_pent, s2⟩, ⟨edge_facet (by decide) e1, ?_⟩, ⟨edge12, edge_facet (by decide) e3, ?_⟩, ⟨edge_facet (by decide) e2, ?_, ?_⟩, below, ?_⟩
  · rintro i (rfl | rfl) <;> norm_num [pent]
  · rintro i (rfl | rfl) <;> norm_num [pent]
  · norm_num [pent]
  · norm_num [pent]
  rcases lt_or_gt_of_ne a10 with neg | pos
  · -- the path is the mirror image
    have mir : ∀ (l : Ici (1 : ℝ)) i, flip2 ((W l).1 (swap5 i)) = pent l i := fun l i => by
      rw [hW, ← flip2_pent, below l i, flip2_apply (pent 1 i)]
      by_cases h : 0 ≤ pent 1 i 1
      · rw [ite_eq_left h]
        rcases h.eq_or_lt with h0 | h0
        · rw [ite_eq_left (by simp [← h0]), flip2_apply]; funext k; fin_cases k <;> simp
        · rw [ite_eq_left (by simp; nlinarith), flip2_apply]; funext k; fin_cases k <;> simp
      · rw [ite_eq_right h, ite_eq_right (by simp; push Not at h; nlinarith), flip2_apply]; funext k; fin_cases k <;> simp
    let σ : Aut (pent 1) := ⟨swap5, s2⟩
    have rn : ∀ (r : Realization (pent 1)) i, (rename σ r).1 i = r.1 (swap5 i) := fun r i => by
      rw [rename_apply]; exact congrArg _ ((Equiv.symm_apply_eq swap5).2 (ss i).symm)
    let g : (ℝ × (Fin 2 → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin 2 → ℝ)) := LinearEquiv.prodCongr (LinearEquiv.refl ℝ ℝ) (LinearEquiv.ofInvolutive flip2 flip2_reflection.2.1)
    have pj : ∀ l : Ici (1 : ℝ), IsProjIso (rename σ (W l)).1 (pent l) (Equiv.refl _) := fun l => ⟨g, fun _ => 1, fun i => ⟨one_pos, by
      rw [one_smul]; refine Prod.ext rfl ?_
      show flip2 ((rename σ (W l)).1 i) = pent l i
      rw [rn, mir]⟩⟩
    have lp : ∀ l : Ici (1 : ℝ), (0 : ℝ) < l := fun l => lt_of_lt_of_le one_pos l.2
    let W' : Ici (1 : ℝ) → Realization (pent 1) := fun l => ⟨pent l, pent_poly (lp l), fun Z => ((rename σ (W l)).2.2 Z).trans (by
      have t := PT4.G.proj_comb (pj l) ((Equiv.refl _) '' Z)
      rw [Equiv.coe_refl, image_id, image_id] at t
      rw [Equiv.coe_refl, image_id]; exact t)⟩
    let ren : ShapeSpace (pent 1) → ShapeSpace (pent 1) := Quot.map (rename σ) fun _ _ h => rename_cls σ h
    have cren : Continuous ren := continuous_quot_lift _ (continuous_quot_mk.comp (rename_continuous σ))
    have cW' : Continuous W' := Continuous.subtype_mk (by
      refine continuous_pi fun i => continuous_pi fun k => ?_
      fin_cases i <;> fin_cases k <;> simp [pent] <;> fun_prop) _
    refine ⟨W', fun l => rfl, cW', fun K hK => ?_⟩
    obtain ⟨L, hL⟩ := far _ (hK.image cren)
    refine ⟨L, fun l hl k => hL l hl ⟨_, k, ?_⟩⟩
    have c1 : cls (rename σ (W l)) = cls (W' l) := Quot.sound (pj l)
    rw [← c1]
    show cls (rename σ (rename σ (W l))) = cls (W l)
    congr 1
    exact Subtype.ext (funext fun i => by rw [rn, rn, ss])
  · refine ⟨W, fun l => funext fun i => ?_, cW, far⟩
    rw [hW, below l i]
    exact if_congr (mul_nonneg_iff_of_pos_left pos) rfl rfl

end NamelessShapes.Remarks
