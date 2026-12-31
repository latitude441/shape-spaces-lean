/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MirrorNoncompact.Move

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: a part of the proof of Theorem E. Written from the Lean proof.

Let w be a realization with a mirror, h the height over the mirror and N the direction with h(N) = 1. Write a form as g = g0 + c h with g0(N) = 0. The form of the mirror image of a face is g0 - c h. For l > 0 let w_l be the polytope whose vertices with h >= 0 stay and whose vertices of height t < 0 go to the height l t. It has the faces of w.
(1) Let A be a facet with all vertices at height >= 0 and one at height > 0, and let g be its form. Then c < 0. At a vertex u of A with h(u) > 0 we have g(u) = 0, and the value of g0 - c h at u is the value of g at the image of u, so it is >= 0; this gives c <= 0, and c = 0 would put the image of u on A at a negative height.
(2) First case: x is a vertex not on A with h(x) > 0. Put a = g0(x) and b = -c h(x) > 0. Let sA and sx be the mirror images. On w_l the values are A(x) = a - b, A(sx) = a + l b, sA(x) = a + b/l and sA(sx) = a - b. The cycle ratio A(sx) sA(x) / (A(x) sA(sx)) is (a + l b)(a + b/l)/(a - b)^2, which has no upper bound for large l.
(3) Second case: x is on A with h(x) > 0, t is on the mirror and not on A, and I is a facet that is its own mirror image and does not contain x. The ratio sA(x) I(sx) A(t) / (I(x) A(sx) sA(t)) is 1/l. It has no upper bound for small l.
(4) Let x and y be two vertices with positive height, A as in (1), and t a vertex with h(t) >= 0 not on A. Some facet I contains y and not x. If I is of the kind of A, or x is not on A, or t is not on A with h(t) > 0, we have the first case. If not, I has vertices of positive and of negative height. Then the coefficient c of I is 0, so I is its own mirror image, t is on the mirror, and we have the second case.
(5) So a continuous function on the space of the classes is not bounded on the path of the classes of w_l. The path is connected and contains the class of w. So the component of this class is not compact.
compact_component. If the component is compact, the conditions of (4) are not met. So there is only one vertex with h > 0, or each facet A as in (1) contains all vertices with h >= 0, and then these vertices are the vertices of A.

=== STATEMENTS
* mirror_main : Let v be a d-polytope and w a realization of v with a mirror. If two different vertices of w have positive height and some facet with all vertices at height >= 0 and one at positive height does not contain some vertex of height >= 0, then the path of the classes of w_l, l > 0, is continuous, goes through the class of w at l = 1 and is in no compact subset of the space of the classes, and the connected component of the class of w is not compact.
* compact_component : Let v be a d-polytope, d any number, and w a realization of v with a mirror. If the connected component of the class of w is compact, then exactly one vertex of w has positive height over the mirror, or the vertices of height >= 0 are exactly the vertices of a facet of w.
* compact_mirror : If the whole space of the classes of a d-polytope v is compact, the same conclusion holds for each realization w of v and each affine reflection that takes each vertex of w to a vertex of w.
* mirror_of_map : An affine reflection T that takes each vertex of a polytope w to a vertex of w is a mirror of w: there are a bijection s of the names and a direction n such that T(w_i) = w_(s(i)) for all i.
-/

/-! # Mirror noncompact

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4Fin

export PU6 (dual_coord)

end PT4Fin

open Module

namespace PT4.MirC

open PU6 (IsPolytope IsFace IsCombIso IsProjIso)

open PT4Fin (Eh hom)

open PT4.G (Real Cls cl base)

open PT4.GConv (Fac)

variable {V : Type} {d : ℕ}

/-- a facet with all its vertices on the closed positive side of the mirror and at least one off the mirror -/
structure Plus (w : V → Fin d → ℝ) (h : Dual ℝ (Eh d)) (A : Set V) : Prop where
  facet : PT4Fin.IsFacet w A
  nonneg : ∀ i ∈ A, 0 ≤ h (1, w i)
  off : ∃ i ∈ A, 0 < h (1, w i)

/-- the conclusion: the path of the moved polytopes starts at the class of w, is continuous and is in no compact subset of M(v); the component of the class of w is not compact -/
def Escapes [Finite V] {v : V → Fin d → ℝ} (w : Real v) {s : V ≃ V} {h : Dual ℝ (Eh d)} {n : Fin d → ℝ} (M : Mirror w.1 s h n) : Prop :=
  Continuous (fun l => cl (moved w M l)) ∧ cl (moved w M ⟨1, Set.mem_Ioi.2 one_pos⟩) = cl w ∧
    (∀ K : Set (Cls v), IsCompact K → ¬ Set.range (fun l => cl (moved w M l)) ⊆ K) ∧ ¬ IsCompact (connectedComponent (cl w))

section

variable {w : V → Fin d → ℝ} {s : V ≃ V} {h : Dual ℝ (Eh d)} {n : Fin d → ℝ}

/-- s has order 2 on the vertices -/
theorem Mirror.invol (M : Mirror w s h n) (hw : IsPolytope w) (i : V) : s (s i) = i := by
  apply hw.2.injective
  rw [M.map, M.ht, M.map]; module

/-- a mirror carries faces to faces -/
theorem Mirror.face (M : Mirror w s h n) {A : Set V} (hA : IsFace w A) : IsFace w (s ⁻¹' A) := by
  obtain ⟨g, h1, rfl⟩ := (PT4Fin.face_iff _ A).1 hA
  have e : ∀ i, (g - (2 * g (0, n)) • h) (1, w i) = g (1, w (s i)) := fun i => by
    rw [M.val]; show g (1, w i) - 2 * g (0, n) * h (1, w i) = _; ring
  refine (PT4Fin.face_iff _ _).2 ⟨g - (2 * g (0, n)) • h, fun i => by rw [e]; exact h1 _, ?_⟩
  ext i; show g (1, w (s i)) = 0 ↔ _
  rw [Set.mem_ofPred_eq, e]

theorem Mirror.pre (M : Mirror w s h n) (hw : IsPolytope w) (A : Set V) : s ⁻¹' (s ⁻¹' A) = A := by
  ext i; show s (s i) ∈ A ↔ _; rw [M.invol hw]

/-- a mirror carries facets to facets -/
theorem Mirror.facet (M : Mirror w s h n) (hw : IsPolytope w) {A : Set V} (hA : PT4Fin.IsFacet w A) : PT4Fin.IsFacet w (s ⁻¹' A) := by
  refine ⟨M.face hA.1, fun q => hA.2.1 (by rw [← M.pre hw A, q]; rfl), fun Z hZ hs => ?_⟩
  rcases hA.2.2 _ (M.face hZ) (by rw [← M.pre hw A]; exact Set.preimage_mono hs) with q | q
  · left; rw [← q, M.pre hw]
  · right; rw [← M.pre hw Z, q]; rfl

/-- (i), (iv): a face with a vertex at a positive height, form g -/
theorem slope_le (M : Mirror w s h n) {g : Dual ℝ (Eh d)} (hg : ∀ i, 0 ≤ g (1, w i)) {u : V} (h1 : 0 < h (1, w u)) (h0 : g (1, w u) = 0) : g (0, n) ≤ 0 := by
  have := hg (s u)
  rw [M.val, h0] at this
  by_contra q
  nlinarith [mul_pos h1 (not_le.1 q)]

theorem slope_ge (M : Mirror w s h n) {g : Dual ℝ (Eh d)} (hg : ∀ i, 0 ≤ g (1, w i)) {u : V} (h1 : h (1, w u) < 0) (h0 : g (1, w u) = 0) : 0 ≤ g (0, n) := by
  have := hg (s u)
  rw [M.val, h0] at this
  by_contra q
  nlinarith [mul_pos_of_neg_of_neg h1 (not_le.1 q)]

theorem Plus.slope (M : Mirror w s h n) {A : Set V} (hA : Plus w h A) {g : Dual ℝ (Eh d)} (hg : ∀ i, 0 ≤ g (1, w i)) (e : A = {i | g (1, w i) = 0}) : g (0, n) < 0 := by
  obtain ⟨u, hu, h1⟩ := hA.off
  have h0 : g (1, w u) = 0 := by rw [e] at hu; exact hu
  refine lt_of_le_of_ne (slope_le M hg h1 h0) fun q => ?_
  have h2 : s u ∈ A := by rw [e]; show g (1, w (s u)) = 0; rw [M.val, h0, q]; ring
  have := hA.nonneg _ h2
  rw [M.ht] at this; linarith

theorem ht_pos {l t : ℝ} (h : 0 ≤ t) : ht l t = t := ite_eq_left h

theorem ht_neg {l t : ℝ} (h : 0 < t) : ht l (-t) = -(l * t) := by unfold ht; rw [ite_eq_right (by linarith)]; ring

/-- the form of the mirror image -/
noncomputable def mir (h : Dual ℝ (Eh d)) (n : Fin d → ℝ) (g : Dual ℝ (Eh d)) : Dual ℝ (Eh d) := g - (2 * g (0, n)) • h

theorem mir_val (M : Mirror w s h n) (g : Dual ℝ (Eh d)) (i : V) : mir h n g (1, w i) = g (1, w (s i)) := by
  rw [M.val]; show g (1, w i) - 2 * g (0, n) * h (1, w i) = _; ring

theorem mir_slope (M : Mirror w s h n) (g : Dual ℝ (Eh d)) : mir h n g (0, n) = - g (0, n) := by
  show g (0, n) - 2 * g (0, n) * h (0, n) = _; rw [M.unit]; ring

end

section

variable [Finite V] {v : V → Fin d → ℝ}

theorem ne_zero_of {f : Dual ℝ (Eh d)} {x : Eh d} (h : f x ≠ 0) : f ≠ 0 := fun q => h (by rw [q]; rfl)

/-- the forms of the moved polytope: from a form g ≥ 0 on w -/
theorem moved_form (w : Real v) {s : V ≃ V} {h : Dual ℝ (Eh d)} {n : Fin d → ℝ} (M : Mirror w.1 s h n) (l : Set.Ioi (0:ℝ)) {g : Dual ℝ (Eh d)} (hg : ∀ i, 0 ≤ g (1, w.1 i)) (i : V) :
    (g (1, w.1 i) = 0 ↔ tr h n 1 l g (1, (moved w M l).1 i) = 0) ∧
      tr h n 1 l g (1, (moved w M l).1 i) = (g (1, w.1 i) - g (0, n) * h (1, w.1 i)) + cf 1 l (g (0, n)) * ht l (h (1, w.1 i)) := by
  have e := mvd_one w.1 h n
  refine ⟨?_, tr_val M 1 l g i⟩
  have := (tr_spec M one_pos l.2 (g := g) (by rw [e]; exact hg) i).2
  rw [e] at this; exact this

/-- (2.3.1): on the path the cycle ratio of A, sA and x, s x is (a + l b)(a + b/l)/(a - b)^2 -/
theorem first_value (hv : IsPolytope v) (w : Real v) {s : V ≃ V} {h : Dual ℝ (Eh d)} {n : Fin d → ℝ} (M : Mirror w.1 s h n) {A : Set V} (hA : Plus w.1 h A)
    {x : V} (hx : 0 < h (1, w.1 x)) (hxA : x ∉ A) :
    ∃ (R : Cls v → ℝ) (a b : ℝ), Continuous R ∧ 0 < b ∧ b < a ∧ ∀ l : Set.Ioi (0:ℝ), R (cl (moved w M l)) = (a ^ 2 + b ^ 2 + a * b * (l + 1 / l)) / (a - b) ^ 2 := by
  obtain ⟨g, g1, g2⟩ := (PT4Fin.face_iff _ A).1 hA.facet.1
  have c0 := hA.slope M g1 g2
  have mem : ∀ i, i ∈ A ↔ g (1, w.1 i) = 0 := fun i => by rw [g2]; rfl
  have gx : 0 < g (1, w.1 x) := lt_of_le_of_ne (g1 x) fun q => hxA ((mem x).2 q.symm)
  have hs : s x ∉ A := fun q => by have := hA.nonneg _ q; rw [M.ht] at this; linarith
  let A' : Fac v := ⟨A, (PT4.GConv.fac_real w A).1 hA.facet⟩
  let B' : Fac v := ⟨s ⁻¹' A, (PT4.GConv.fac_real w _).1 (M.facet w.2.1 hA.facet)⟩
  obtain ⟨R, hR, val⟩ := ratio hv ![s x, x] ![A', B'] (Equiv.swap 0 1)
    (by intro i; fin_cases i; exacts [hs, hs]) (by intro i; fin_cases i; exacts [(by show s (s x) ∉ A; rwa [M.invol w.2.1]), hxA])
  set c := g (0, n)
  have hb : 0 < -c * h (1, w.1 x) := mul_pos (by linarith) hx
  refine ⟨R, g (1, w.1 x) - c * h (1, w.1 x), -c * h (1, w.1 x), hR, hb, by linarith, fun l => ?_⟩
  have l0 : (0:ℝ) < l := l.2
  have m1 : ∀ i, 0 ≤ mir h n g (1, w.1 i) := fun i => by rw [mir_val M]; exact g1 _
  have fg := fun i => moved_form w M l g1 i
  have fm := fun i => moved_form w M l m1 i
  have cg : cf 1 l c = c := ite_eq_right (not_le.2 c0)
  have cm : cf 1 l (mir h n g (0, n)) = -c / l := by rw [mir_slope M]; unfold cf; rw [ite_eq_left (by linarith), mul_one]
  have e1 : tr h n 1 l g (1, (moved w M l).1 (s x)) = (g (1, w.1 x) - c * h (1, w.1 x)) + l * (-c * h (1, w.1 x)) := by
    rw [(fg _).2, cg, M.ht, M.val, ht_neg hx]; ring
  have e2 : tr h n 1 l g (1, (moved w M l).1 x) = g (1, w.1 x) := by
    rw [(fg _).2, cg, ht_pos hx.le]; ring
  have e3 : tr h n 1 l (mir h n g) (1, (moved w M l).1 (s x)) = g (1, w.1 x) := by
    rw [(fm _).2, cm, M.ht, mir_val M, mir_slope M, M.invol w.2.1, ht_neg hx]; field_simp; ring
  have e4 : tr h n 1 l (mir h n g) (1, (moved w M l).1 x) = (g (1, w.1 x) - c * h (1, w.1 x)) + (-c * h (1, w.1 x)) / l := by
    rw [(fm _).2, cm, mir_val M, mir_slope M, ht_pos hx.le, M.val]; field_simp; ring
  rw [val (moved w M l) ![tr h n 1 l g, tr h n 1 l (mir h n g)] ?_ ?_]
  · simp only [Fin.prod_univ_two, Equiv.swap_apply_left, Equiv.swap_apply_right, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [e1, e2, e3, e4]
    have : g (1, w.1 x) - c * h (1, w.1 x) - -c * h (1, w.1 x) = g (1, w.1 x) := by ring
    rw [this]; field_simp; ring
  · intro i; fin_cases i
    · exact ne_zero_of (x := (1, (moved w M l).1 x)) (by show tr h n 1 l g _ ≠ 0; rw [e2]; exact gx.ne')
    · exact ne_zero_of (x := (1, (moved w M l).1 (s x))) (by show tr h n 1 l (mir h n g) _ ≠ 0; rw [e3]; exact gx.ne')
  · intro i; fin_cases i
    · intro j hj; exact (fg j).1.1 ((mem j).1 hj)
    · intro j hj; exact (fm j).1.1 (by rw [mir_val M]; exact (mem _).1 hj)

theorem esc (w : Real v) {s : V ≃ V} {h : Dual ℝ (Eh d)} {n : Fin d → ℝ} (M : Mirror w.1 s h n) {R : Cls v → ℝ} (hR : Continuous R)
    (hu : ∀ C : ℝ, ∃ l, C < R (cl (moved w M l))) : Escapes w M := by
  have hc : Continuous fun l => cl (moved w M l) := continuous_quot_mk.comp (moved_cont w M)
  have h1 := escape hR hc hu ⟨1, Set.mem_Ioi.2 one_pos⟩
  have e : cl (moved w M ⟨1, Set.mem_Ioi.2 one_pos⟩) = cl w := by rw [moved_one]
  refine ⟨hc, e, h1.1, ?_⟩
  have := h1.2
  simp only [e] at this
  exact this

/-- THE FIRST CASE (2.3): some plus facet A misses a vertex x that is strictly on the positive side. Every dimension d, every realization w with a mirror. -/
theorem mirror_first (hv : IsPolytope v) (w : Real v) {s : V ≃ V} {h : Dual ℝ (Eh d)} {n : Fin d → ℝ} (M : Mirror w.1 s h n) {A : Set V} (hA : Plus w.1 h A)
    {x : V} (hx : 0 < h (1, w.1 x)) (hxA : x ∉ A) : Escapes w M := by
  obtain ⟨R, a, b, hR, hb, hab, val⟩ := first_value hv w M hA hx hxA
  refine esc w M hR fun C => ?_
  have h2 : 0 < (a - b) ^ 2 := by have : 0 < a - b := by linarith
                                  positivity
  have ha : 0 < a := by linarith
  have hl : (0:ℝ) < (|C| + 1) * (a - b) ^ 2 / (a * b) := by positivity
  refine ⟨⟨_, hl⟩, ?_⟩
  rw [val, lt_div_iff₀ h2]
  show C * (a - b) ^ 2 < a ^ 2 + b ^ 2 + a * b * ((|C| + 1) * (a - b) ^ 2 / (a * b) + 1 / ((|C| + 1) * (a - b) ^ 2 / (a * b)))
  have e : a * b * ((|C| + 1) * (a - b) ^ 2 / (a * b)) = (|C| + 1) * (a - b) ^ 2 := by field_simp
  have p : 0 < a * b * (1 / ((|C| + 1) * (a - b) ^ 2 / (a * b))) := by positivity
  have q : C * (a - b) ^ 2 ≤ |C| * (a - b) ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self C) h2.le
  rw [mul_add, e]
  nlinarith [sq_nonneg a, sq_nonneg b]

/-- THE SECOND CASE (2.4), core: x on the plus facet A, t on the mirror and not on A, I a facet of slope 0 without x: the ratio is 1/l -/
theorem second_value (hv : IsPolytope v) (w : Real v) {s : V ≃ V} {h : Dual ℝ (Eh d)} {n : Fin d → ℝ} (M : Mirror w.1 s h n) {A : Set V} (hA : Plus w.1 h A)
    {x : V} (hx : 0 < h (1, w.1 x)) (hxA : x ∈ A) {t : V} (ht0 : h (1, w.1 t) = 0) (htA : t ∉ A) {I : Set V} (hI : PT4Fin.IsFacet w.1 I) (hxI : x ∉ I)
    {y z : V} (hy : y ∈ I) (hy0 : 0 < h (1, w.1 y)) (hz : z ∈ I) (hz0 : h (1, w.1 z) < 0) :
    ∃ R : Cls v → ℝ, Continuous R ∧ ∀ l : Set.Ioi (0:ℝ), R (cl (moved w M l)) = 1 / l := by
  obtain ⟨g, g1, g2⟩ := (PT4Fin.face_iff _ A).1 hA.facet.1
  obtain ⟨f, f1, f2⟩ := (PT4Fin.face_iff _ I).1 hI.1
  have c0 := hA.slope M g1 g2
  have mem : ∀ i, i ∈ A ↔ g (1, w.1 i) = 0 := fun i => by rw [g2]; rfl
  have memI : ∀ i, i ∈ I ↔ f (1, w.1 i) = 0 := fun i => by rw [f2]; rfl
  have s0 : f (0, n) = 0 := le_antisymm (slope_le M f1 hy0 ((memI y).1 hy)) (slope_ge M f1 hz0 ((memI z).1 hz))
  have fx : 0 < f (1, w.1 x) := lt_of_le_of_ne (f1 x) fun q => hxI ((memI x).2 q.symm)
  have gt : 0 < g (1, w.1 t) := lt_of_le_of_ne (g1 t) fun q => htA ((mem t).2 q.symm)
  have hs : s x ∉ A := fun q => by have := hA.nonneg _ q; rw [M.ht] at this; linarith
  have hsI : s x ∉ I := fun q => hxI ((memI x).2 (by have := (memI _).1 q; rw [M.val, s0] at this; linarith))
  have st : w.1 (s t) = w.1 t := by rw [M.map, ht0]; simp
  have gst : s t ∉ A := fun q => htA ((mem t).2 (by have := (mem _).1 q; rwa [st] at this))
  let A' : Fac v := ⟨A, (PT4.GConv.fac_real w A).1 hA.facet⟩
  let B' : Fac v := ⟨s ⁻¹' A, (PT4.GConv.fac_real w _).1 (M.facet w.2.1 hA.facet)⟩
  let I' : Fac v := ⟨I, (PT4.GConv.fac_real w I).1 hI⟩
  obtain ⟨R, hR, val⟩ := ratio hv ![x, s x, t] ![B', I', A'] (finRotate 3)
    (by intro i; fin_cases i; exacts [hs, hsI, htA]) (by intro i; fin_cases i; exacts [hxI, hs, gst])
  refine ⟨R, hR, fun l => ?_⟩
  set c := g (0, n)
  have l0 : (0:ℝ) < l := l.2
  have gx := (mem x).1 hxA
  have m1 : ∀ i, 0 ≤ mir h n g (1, w.1 i) := fun i => by rw [mir_val M]; exact g1 _
  have fg := fun i => moved_form w M l g1 i
  have fm := fun i => moved_form w M l m1 i
  have ff := fun i => moved_form w M l f1 i
  have cg : cf 1 l c = c := ite_eq_right (not_le.2 c0)
  have cm : cf 1 l (mir h n g (0, n)) = -c / l := by rw [mir_slope M]; unfold cf; rw [ite_eq_left (by linarith), mul_one]
  have c1 : cf 1 l (f (0, n)) = 0 := by rw [s0]; simp [cf]
  have hb : 0 < -c * h (1, w.1 x) := mul_pos (by linarith) hx
  have e1 : tr h n 1 l (mir h n g) (1, (moved w M l).1 x) = -c * h (1, w.1 x) * (1 + 1 / l) := by
    rw [(fm _).2, cm, mir_val M, mir_slope M, ht_pos hx.le, M.val, gx]; field_simp; ring
  have e2 : tr h n 1 l f (1, (moved w M l).1 x) = f (1, w.1 x) := by rw [(ff _).2, c1, s0]; ring
  have e3 : tr h n 1 l f (1, (moved w M l).1 (s x)) = f (1, w.1 x) := by rw [(ff _).2, c1, M.val, s0]; ring
  have e4 : tr h n 1 l g (1, (moved w M l).1 (s x)) = -c * h (1, w.1 x) * (1 + l) := by
    rw [(fg _).2, cg, M.ht, M.val, gx, ht_neg hx]; ring
  have e5 : tr h n 1 l g (1, (moved w M l).1 t) = g (1, w.1 t) := by rw [(fg _).2, ht0, ht_pos le_rfl]; ring
  have e6 : tr h n 1 l (mir h n g) (1, (moved w M l).1 t) = g (1, w.1 t) := by rw [(fm _).2, ht0, ht_pos le_rfl, mir_val M, st]; ring
  rw [val (moved w M l) ![tr h n 1 l (mir h n g), tr h n 1 l f, tr h n 1 l g] ?_ ?_]
  · have r0 : finRotate 3 0 = 1 := by decide
    have r1 : finRotate 3 1 = 2 := by decide
    have r2 : finRotate 3 2 = 0 := by decide
    rw [Fin.prod_univ_three, r0, r1, r2]
    show tr h n 1 l (mir h n g) (1, (moved w M l).1 x) / tr h n 1 l f (1, (moved w M l).1 x) * (tr h n 1 l f (1, (moved w M l).1 (s x)) / tr h n 1 l g (1, (moved w M l).1 (s x))) *
      (tr h n 1 l g (1, (moved w M l).1 t) / tr h n 1 l (mir h n g) (1, (moved w M l).1 t)) = _
    rw [e1, e2, e3, e4, e5, e6]
    have := hb.ne'
    generalize -c * h (1, w.1 x) = b at *
    have : (1 + (l:ℝ)) ≠ 0 := by positivity
    field_simp
    ring
  · intro i; fin_cases i
    · exact ne_zero_of (x := (1, (moved w M l).1 t)) (by show tr h n 1 l (mir h n g) _ ≠ 0; rw [e6]; exact gt.ne')
    · exact ne_zero_of (x := (1, (moved w M l).1 x)) (by show tr h n 1 l f _ ≠ 0; rw [e2]; exact fx.ne')
    · exact ne_zero_of (x := (1, (moved w M l).1 t)) (by show tr h n 1 l g _ ≠ 0; rw [e5]; exact gt.ne')
  · intro i; fin_cases i
    · intro j hj; exact (fm j).1.1 (by rw [mir_val M]; exact (mem _).1 hj)
    · intro j hj; exact (ff j).1.1 ((memI j).1 hj)
    · intro j hj; exact (fg j).1.1 ((mem j).1 hj)

/-- some facet contains y and not x -/
theorem facet_sep (w : Real v) {x y : V} (hxy : x ≠ y) : ∃ I, PT4Fin.IsFacet w.1 I ∧ y ∈ I ∧ x ∉ I := by
  obtain ⟨Z, h1, h2⟩ := PT4.GConv.fac_sep w.1 {y} ((PT4.GConv.isFace_vf _ _).1 (PT4Fin.face_vertex w.1 w.2.1.2 y)) x hxy
  exact ⟨Z.1, Z.2, h1 rfl, h2⟩

/-- BOTH CASES IN ONE STATEMENT: two vertices x, y are strictly on the positive side, and some plus facet A misses a vertex t of the closed positive side -/
theorem mirror_main (hv : IsPolytope v) (w : Real v) {s : V ≃ V} {h : Dual ℝ (Eh d)} {n : Fin d → ℝ} (M : Mirror w.1 s h n) {A : Set V} (hA : Plus w.1 h A)
    {x y : V} (hxy : x ≠ y) (hx : 0 < h (1, w.1 x)) (hy : 0 < h (1, w.1 y)) {t : V} (ht : 0 ≤ h (1, w.1 t)) (htA : t ∉ A) : Escapes w M := by
  rcases ht.eq_or_lt with h0 | h0
  · by_cases hxA : x ∈ A
    · obtain ⟨I, hI, hyI, hxI⟩ := facet_sep w hxy
      by_cases q : ∀ i ∈ I, 0 ≤ h (1, w.1 i)
      · exact mirror_first hv w M ⟨hI, q, y, hyI, hy⟩ hx hxI
      · push Not at q
        obtain ⟨z, hz, hz0⟩ := q
        obtain ⟨R, hR, val⟩ := second_value hv w M hA hx hxA h0.symm htA hI hxI hyI hy hz hz0
        refine esc w M hR fun C => ⟨⟨1 / (|C| + 1), Set.mem_Ioi.2 (by positivity)⟩, ?_⟩
        rw [val]
        show C < 1 / (1 / (|C| + 1))
        rw [one_div_one_div]
        linarith [le_abs_self C]
    · exact mirror_first hv w M hA hx hxA
  · exact mirror_first hv w M hA h0 htA

/-- each mirror has a plus facet through each vertex on the positive side -/
theorem exists_plus (w : Real v) {s : V ≃ V} {h : Dual ℝ (Eh d)} {n : Fin d → ℝ} (M : Mirror w.1 s h n) {x : V} (hx : 0 < h (1, w.1 x)) : ∃ A, Plus w.1 h A ∧ x ∈ A := by
  have ne : s x ≠ x := fun q => by have := M.ht x; rw [q] at this; linarith
  obtain ⟨I, hI, hxI, hsI⟩ := facet_sep w ne
  refine ⟨I, ⟨hI, fun z hz => ?_, x, hxI, hx⟩, hxI⟩
  by_contra q
  obtain ⟨f, f1, f2⟩ := (PT4Fin.face_iff _ I).1 hI.1
  have memI : ∀ i, i ∈ I ↔ f (1, w.1 i) = 0 := fun i => by rw [f2]; rfl
  have s0 : f (0, n) = 0 := le_antisymm (slope_le M f1 hx ((memI x).1 hxI)) (slope_ge M f1 (not_le.1 q) ((memI z).1 hz))
  exact hsI ((memI _).2 (by rw [M.val, s0, (memI x).1 hxI]; ring))

omit [Finite V] in
/-- some vertex is on the positive side -/
theorem exists_pos (w : Real v) {s : V ≃ V} {h : Dual ℝ (Eh d)} {n : Fin d → ℝ} (M : Mirror w.1 s h n) : ∃ x, 0 < h (1, w.1 x) := by
  by_contra q
  push Not at q
  have h0 : ∀ i, h (1, w.1 i) = 0 := fun i => le_antisymm (q i) (by have := q (s i); rw [M.ht] at this; linarith)
  have h1 : (⊤ : Submodule ℝ (Eh d)) ≤ LinearMap.ker h := by
    rw [← PT4Fin.span_of_affine w.1 w.2.1.1, Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact h0 i
  have : h (0, n) = 0 := h1 (show ((0, n) : Eh d) ∈ ⊤ from trivial)
  rw [M.unit] at this; exact one_ne_zero this

/-- (2.5), WHAT IS LEFT: if the component of the class of w is compact, then a mirror of w has exactly ONE vertex on its positive side, or the vertices of its closed positive
side are ONE FACET -/
theorem compact_component (hv : IsPolytope v) (w : Real v) {s : V ≃ V} {h : Dual ℝ (Eh d)} {n : Fin d → ℝ} (M : Mirror w.1 s h n) (hK : IsCompact (connectedComponent (cl w))) :
    (∃! x, 0 < h (1, w.1 x)) ∨ PT4Fin.IsFacet w.1 {i | 0 ≤ h (1, w.1 i)} := by
  obtain ⟨x, hx⟩ := exists_pos w M
  obtain ⟨A, hA, -⟩ := exists_plus w M hx
  by_cases q : ∃ y, 0 < h (1, w.1 y) ∧ y ≠ x
  · obtain ⟨y, hy, hyx⟩ := q
    right
    have : A = {i | 0 ≤ h (1, w.1 i)} := by
      refine Set.Subset.antisymm hA.nonneg fun t ht => ?_
      by_contra htA
      exact (mirror_main hv w M hA hyx hy hx ht htA).2.2.2 hK
    rw [← this]; exact hA.facet
  · push Not at q
    exact .inl ⟨x, hx, fun y hy => q y hy⟩

/-- the same when the whole space M(v) is compact; in particular when v has finitely many classes -/
theorem compact_space (hv : IsPolytope v) [CompactSpace (Cls v)] (w : Real v) {s : V ≃ V} {h : Dual ℝ (Eh d)} {n : Fin d → ℝ} (M : Mirror w.1 s h n) :
    (∃! x, 0 < h (1, w.1 x)) ∨ PT4Fin.IsFacet w.1 {i | 0 ≤ h (1, w.1 i)} :=
  compact_component hv w M isClosed_connectedComponent.isCompact

end

end PT4.MirC

open Module

namespace PT4.MirC

open PU6 (IsPolytope IsFace IsCombIso IsProjIso)

open PT4Fin (Eh hom)

open PT4.G (Real Cls cl base)

section

variable {d : ℕ}

/-- T is an affine reflection with the mirror {f = 0}: T is not the identity, T T = 1, and T fixes each point of the hyperplane f = 0 -/
structure IsRefl (T : (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ)) (f : Dual ℝ (Eh d)) : Prop where
  hyper : ∃ u, f (0, u) ≠ 0
  fix : ∀ x, f (1, x) = 0 → T x = x
  invol : ∀ x, T (T x) = x
  ne : ∃ x, T x ≠ x

theorem split_form (f : Dual ℝ (Eh d)) (x y : Fin d → ℝ) (t : ℝ) : f (1, x + t • y) = f (1, x) + t * f (0, y) := by
  rw [hom_add, map_add, map_smul, smul_eq_mul]

theorem aff_add (T : (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ)) (x y : Fin d → ℝ) (t : ℝ) : T (x + t • y) = T x + t • T.linear y := by
  have := T.map_vadd x (t • y)
  rw [vadd_eq_add, vadd_eq_add, map_smul] at this
  rw [add_comm x, this, add_comm]

/-- the affine reflections are exactly the maps x ↦ x - 2 f(x) n with f(0,n) = 1 -/
theorem reflection_iff (T : (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ)) (f : Dual ℝ (Eh d)) :
    IsRefl T f ↔ ∃ n, f (0, n) = 1 ∧ ∀ x, T x = x - (2 * f (1, x)) • n := by
  constructor
  · rintro ⟨⟨u0, hu0⟩, h1, h2, z, hz⟩
    obtain ⟨u, hu⟩ : ∃ u, f (0, u) = 1 := ⟨(f (0, u0))⁻¹ • u0, by
      have : ((0, (f (0, u0))⁻¹ • u0) : Eh d) = (f (0, u0))⁻¹ • (0, u0) := by ext <;> simp
      rw [this, map_smul, smul_eq_mul, inv_mul_cancel₀ hu0]⟩
    set m := u - T.linear u with hm
    have e : ∀ x, T x = x - f (1, x) • m := fun x => by
      have h3 : f (1, x + (-f (1, x)) • u) = 0 := by rw [split_form, hu]; ring
      have h4 := h1 _ h3
      rw [aff_add] at h4
      have : T x = x + (-f (1, x)) • u - (-f (1, x)) • T.linear u := by rw [← h4]; abel
      rw [this, hm]; module
    have m0 : m ≠ 0 := fun q => hz (by rw [e, q, smul_zero, sub_zero])
    have fz : f (1, z) ≠ 0 := fun q => hz (h1 z q)
    have h5 : f (0, m) = 2 := by
      have h6 := h2 z
      have h7 : f (1, z - f (1, z) • m) = f (1, z) - f (1, z) * f (0, m) := by rw [sub_eq_add_neg, ← neg_smul, split_form]; ring
      rw [e z, e, h7] at h6
      have h8 : (f (1, z) * (2 - f (0, m))) • m = 0 := by
        have : z - (z - f (1, z) • m - (f (1, z) - f (1, z) * f (0, m)) • m) = 0 := by rw [h6, sub_self]
        rw [← this]; module
      rcases smul_eq_zero.1 h8 with q | q
      · rcases mul_eq_zero.1 q with q | q
        · exact absurd q fz
        · linarith
      · exact absurd q m0
    refine ⟨(1 / 2 : ℝ) • m, ?_, fun x => ?_⟩
    · have : ((0, (1 / 2 : ℝ) • m) : Eh d) = (1 / 2 : ℝ) • (0, m) := by ext <;> simp
      rw [this, map_smul, h5]; norm_num
    · rw [e]; module
  · rintro ⟨n, hn, h1⟩
    have h2 : ∀ x, f (1, x - (2 * f (1, x)) • n) = - f (1, x) := fun x => by rw [sub_eq_add_neg, ← neg_smul, split_form, hn]; ring
    refine ⟨⟨n, by rw [hn]; exact one_ne_zero⟩, fun x hx => by rw [h1, hx]; simp, fun x => by rw [h1 (T x), h1 x, h2]; module, ?_⟩
    have n0 : n ≠ 0 := fun q => by
      have : ((0, n) : Eh d) = 0 := by rw [q]; rfl
      rw [this, map_zero] at hn; exact zero_ne_one hn
    by_cases q : f (1, 0) = 0
    · refine ⟨n, fun h => n0 ?_⟩
      have h3 : f (1, n) = 1 := by have := split_form f 0 n 1; rw [zero_add, one_smul, q, hn] at this; linarith
      rw [h1, h3] at h
      have : (2 : ℝ) • n = n - (n - (2 * 1 : ℝ) • n) := by module
      rw [h, sub_self] at this
      exact (smul_eq_zero.1 this).resolve_left two_ne_zero
    · refine ⟨0, fun h => n0 ?_⟩
      rw [h1, zero_sub, neg_eq_zero] at h
      exact (smul_eq_zero.1 h).resolve_left (mul_ne_zero two_ne_zero q)

/-- an affine reflection that maps the vertex set of a polytope to itself is a `Mirror` with the same f -/
theorem mirror_of_map {V : Type} {w : V → Fin d → ℝ} (hw : IsPolytope w) {T : (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ)} {f : Dual ℝ (Eh d)} (hT : IsRefl T f)
    (hs : ∀ i, ∃ j, T (w i) = w j) : ∃ (s : V ≃ V) (n : Fin d → ℝ), Mirror w s f n ∧ ∀ i, w (s i) = T (w i) := by
  obtain ⟨n, h1, h2⟩ := (reflection_iff T f).1 hT
  choose s hs using hs
  have inv : Function.Involutive s := fun i => hw.2.injective (by rw [← hs, ← hs, hT.invol])
  exact ⟨inv.toPerm, n, ⟨h1, fun i => (hs i).symm.trans (h2 _)⟩, fun i => (hs i).symm⟩

end

end PT4.MirC

open Module

namespace PT4.MirC

open PU6 (IsPolytope)

open PT4Fin (Eh)

open PT4.G (Real Cls cl base)

variable {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ}

/-- A COMPACT SPACE OF CLASSES: each affine mirror of each realization has exactly one vertex on its positive side, or the vertices of its closed positive side are one facet -/
theorem compact_mirror (hv : IsPolytope v) (hK : CompactSpace (Cls v)) (w : Real v) {T : (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ)} {f : Dual ℝ (Eh d)} (hT : IsRefl T f)
    (hs : ∀ i, ∃ j, T (w.1 i) = w.1 j) : (∃! x, 0 < f (1, w.1 x)) ∨ PT4Fin.IsFacet w.1 {i | 0 ≤ f (1, w.1 i)} := by
  obtain ⟨s, n, M, -⟩ := mirror_of_map w.2.1 hT hs
  exact compact_space hv w M

end PT4.MirC
