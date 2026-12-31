/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Restrict.Slack

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: a part of the proof of Theorem E. Written from the Lean proof.

Write a form g on R x R^d as g = g0 + c h, where h is the height over the mirror, N = (0, n) is the direction of the reflection, h(N) = 1 and g0(N) = 0. For l > 0 the moved vertex w_l(i) has the same value of g0 as w(i), and its height is h_i if h_i >= 0 and l h_i if h_i < 0.
face_mvd_iff. Let g >= 0 at all vertices of w_l. For h_i > 0 the vertices i and s(i) have the values g0_i + c h_i and g0_i - c l h_i. So g0_i > 0 or c h_i = 0. For another number m > 0 put c' = c if c < 0 and c' = c l/m if c >= 0. Then g0 + c' h is >= 0 at all vertices of w_m and is 0 at the same vertices. So w_l and w_m have the same faces, and w = w_1.
poly_mvd. The single vertices are faces of w_l, so its points are convexly independent. They span R^d, because the difference of w_l(i) and w_l(s(i)) is (1 + l) h_i N and the vertices of w span.
ratio. The product of the values A_i(x_i)/A_(p(i))(x_i) does not change when a facet form gets a factor or a vertex vector gets a positive factor, or when a linear bijection is applied. So it is a function of the class. It is continuous, because the facet forms can be written as determinants in the vertices.
escape. The image of a compact set under a continuous real function is bounded. The path is connected, so the component of each of its points contains the whole path.

=== STATEMENTS
* face_mvd_iff : For a polytope w with a mirror and each l > 0 a set of names is a face of w if and only if it is a face of the moved polytope w_l.
* ratio : Let v be a d-polytope, x_1, .., x_k vertices, A_1, .., A_k facets and p a permutation of 1, .., k such that x_i is neither on A_i nor on A_(p(i)). There is a continuous function R on the space of the classes with names such that for each realization w and all linear forms a_i, not 0, that are 0 at the vertices of A_i, R(class of w) is the product of the numbers a_i(1, w(x_i)) / a_(p(i))(1, w(x_i)).
* escape : If a continuous real function has no upper bound on a continuous path that is indexed by the numbers l > 0, then the path is in no compact set, and the connected component of each point of the path is not compact.
* poly_mvd : For a polytope w with a mirror and each l > 0 the points of w_l are the vertices of a d-polytope.
-/

/-! # Mirror noncompact: move

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.MirC

export PT4.G (Real)

end PT4.MirC

open Module

namespace PT4.MirC

open PU6 (IsPolytope IsFace IsCombIso IsProjIso)

open PT4Fin (Eh hom)

open PT4.G (Real)

variable {V : Type} {d : ℕ}

/-- the reflection x ↦ x - 2 h(1,x) n, h(0,n) = 1, carries the vertex i to the vertex s i -/
structure Mirror (w : V → Fin d → ℝ) (s : V ≃ V) (h : Dual ℝ (Eh d)) (n : Fin d → ℝ) : Prop where
  unit : h (0, n) = 1
  map : ∀ i, w (s i) = w i - (2 * h (1, w i)) • n

/-- the heights after the move: h for h ≥ 0, l h for h < 0 -/
noncomputable def ht (l t : ℝ) : ℝ := if 0 ≤ t then t else l * t

/-- the moved vertices: those on the negative side go to l times their height -/
noncomputable def mvd (w : V → Fin d → ℝ) (h : Dual ℝ (Eh d)) (n : Fin d → ℝ) (l : ℝ) : V → Fin d → ℝ :=
  fun i => w i + (ht l (h (1, w i)) - h (1, w i)) • n

theorem mvd_one (w : V → Fin d → ℝ) (h : Dual ℝ (Eh d)) (n : Fin d → ℝ) : mvd w h n 1 = w := by
  funext i; simp [mvd, ht]

theorem hom_add (x n : Fin d → ℝ) (t : ℝ) : ((1, x + t • n) : Eh d) = (1, x) + t • (0, n) := by
  ext <;> simp

/-- the value of a form at a moved vertex -/
theorem val_mvd (g h : Dual ℝ (Eh d)) (w : V → Fin d → ℝ) (n : Fin d → ℝ) (l : ℝ) (i : V) :
    g (1, mvd w h n l i) = (g (1, w i) - g (0, n) * h (1, w i)) + g (0, n) * ht l (h (1, w i)) := by
  rw [mvd, hom_add, map_add, map_smul, smul_eq_mul]; ring

theorem Mirror.val {w : V → Fin d → ℝ} {s : V ≃ V} {h : Dual ℝ (Eh d)} {n : Fin d → ℝ} (M : Mirror w s h n) (g : Dual ℝ (Eh d)) (i : V) :
    g (1, w (s i)) = g (1, w i) - 2 * h (1, w i) * g (0, n) := by
  have : w (s i) = w i + (-(2 * h (1, w i))) • n := by rw [M.map i, neg_smul, sub_eq_add_neg]
  rw [this, hom_add, map_add, map_smul, smul_eq_mul]; ring

theorem Mirror.ht {w : V → Fin d → ℝ} {s : V ≃ V} {h : Dual ℝ (Eh d)} {n : Fin d → ℝ} (M : Mirror w s h n) (i : V) : h (1, w (s i)) = - h (1, w i) := by
  rw [M.val h i, M.unit]; ring

/-- the new factor of the height in the form -/
noncomputable def cf (l m c : ℝ) : ℝ := if 0 ≤ c then c * l / m else c

theorem face_num {l m p c t : ℝ} (hl : 0 < l) (hm : 0 < m) (h1 : 0 ≤ p + c * ht l t) (h2 : 0 ≤ p + c * ht l (-t)) :
    0 ≤ p + cf l m c * ht m t ∧ (p + c * ht l t = 0 ↔ p + cf l m c * ht m t = 0) := by
  unfold ht cf at *
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [ite_eq_right (not_le.2 ht)] at h1 ⊢
    rw [ite_eq_left (by linarith : (0:ℝ) ≤ -t)] at h2
    rw [ite_eq_right (not_le.2 ht)]
    split_ifs with hc
    · have : c * l / m * (m * t) = c * (l * t) := by field_simp
      rw [this]; exact ⟨h1, Iff.rfl⟩
    · have hc := not_le.1 hc
      have a := mul_pos_of_neg_of_neg hc ht
      have b := mul_pos hl a
      have b' := mul_pos hm a
      have e : c * (l * t) = l * (c * t) := by ring
      have e' : c * (m * t) = m * (c * t) := by ring
      rw [e] at h1 ⊢; rw [e']
      refine ⟨by nlinarith, ⟨fun q => ?_, fun q => ?_⟩⟩ <;> nlinarith
  · simp at *; exact h1
  · rw [ite_eq_left ht.le] at h1 ⊢
    rw [ite_eq_right (by linarith : ¬ (0:ℝ) ≤ -t)] at h2
    rw [ite_eq_left ht.le]
    split_ifs with hc
    · rcases hc.eq_or_lt with rfl | hc
      · simp at *; exact h1
      · have a := mul_pos hc ht
        have b := mul_pos hl a
        have e : c * (l * -t) = -(l * (c * t)) := by ring
        rw [e] at h2
        have b' : 0 < c * l / m * t := by positivity
        exact ⟨by linarith, ⟨fun q => by linarith, fun q => by linarith⟩⟩
    · exact ⟨h1, Iff.rfl⟩

/-- the form on w_m that belongs to the form g on w_l -/
noncomputable def tr (h : Dual ℝ (Eh d)) (n : Fin d → ℝ) (l m : ℝ) (g : Dual ℝ (Eh d)) : Dual ℝ (Eh d) := g + (cf l m (g (0, n)) - g (0, n)) • h

theorem tr_val {w : V → Fin d → ℝ} {s : V ≃ V} {h : Dual ℝ (Eh d)} {n : Fin d → ℝ} (M : Mirror w s h n) (l m : ℝ) (g : Dual ℝ (Eh d)) (i : V) :
    tr h n l m g (1, mvd w h n m i) = (g (1, w i) - g (0, n) * h (1, w i)) + cf l m (g (0, n)) * ht m (h (1, w i)) := by
  have e : ∀ x, tr h n l m g x = g x + (cf l m (g (0, n)) - g (0, n)) * h x := fun x => rfl
  rw [val_mvd, e, e, M.unit]; ring

/-- the values of g on w_l and of the new form on w_m have the same zeros -/
theorem tr_spec {w : V → Fin d → ℝ} {s : V ≃ V} {h : Dual ℝ (Eh d)} {n : Fin d → ℝ} (M : Mirror w s h n) {l m : ℝ} (hl : 0 < l) (hm : 0 < m) {g : Dual ℝ (Eh d)}
    (hg : ∀ i, 0 ≤ g (1, mvd w h n l i)) (i : V) :
    0 ≤ tr h n l m g (1, mvd w h n m i) ∧ (g (1, mvd w h n l i) = 0 ↔ tr h n l m g (1, mvd w h n m i) = 0) := by
  rw [tr_val M, val_mvd]
  refine face_num hl hm (by rw [← val_mvd]; exact hg i) ?_
  have h1 := hg (s i)
  rw [val_mvd, M.ht, M.val] at h1
  linarith

/-- each face of w_l is a face of w_m -/
theorem face_mvd {w : V → Fin d → ℝ} {s : V ≃ V} {h : Dual ℝ (Eh d)} {n : Fin d → ℝ} (M : Mirror w s h n) {l m : ℝ} (hl : 0 < l) (hm : 0 < m) {Z : Set V}
    (hZ : IsFace (mvd w h n l) Z) : IsFace (mvd w h n m) Z := by
  obtain ⟨g, h1, rfl⟩ := (PT4Fin.face_iff _ Z).1 hZ
  refine (PT4Fin.face_iff _ _).2 ⟨tr h n l m g, fun i => (tr_spec M hl hm h1 i).1, ?_⟩
  ext i; exact (tr_spec M hl hm h1 i).2

theorem face_mvd_iff {w : V → Fin d → ℝ} {s : V ≃ V} {h : Dual ℝ (Eh d)} {n : Fin d → ℝ} (M : Mirror w s h n) {l : ℝ} (hl : 0 < l) (Z : Set V) :
    IsFace w Z ↔ IsFace (mvd w h n l) Z := by
  have e := mvd_one w h n
  exact ⟨fun q => face_mvd M one_pos hl (by rwa [e]), fun q => by have := face_mvd M hl one_pos q; rwa [e] at this⟩

/-- the moved points are the vertices of a d-polytope -/
theorem poly_mvd [Finite V] {w : V → Fin d → ℝ} (hw : IsPolytope w) {s : V ≃ V} {h : Dual ℝ (Eh d)} {n : Fin d → ℝ} (M : Mirror w s h n) {l : ℝ} (hl : 0 < l) :
    IsPolytope (mvd w h n l) := by
  have := Fintype.ofFinite V
  refine ⟨PT4Fin.affine_of_span _ ?_, PT4Fin.convexIndependent_of_faces _ fun j => (face_mvd_iff M hl _).1 (PT4Fin.face_vertex w hw.2 j)⟩
  have sp := PT4Fin.span_of_affine w hw.1
  set W := Submodule.span ℝ (Set.range fun i => ((1, mvd w h n l i) : Eh d))
  have mem : ∀ i, ((1, mvd w h n l i) : Eh d) ∈ W := fun i => Submodule.subset_span ⟨i, rfl⟩
  have ex : ∃ i, 0 < h (1, w i) := by
    by_contra q
    push Not at q
    have h0 : ∀ i, h (1, w i) = 0 := fun i => le_antisymm (q i) (by have := q (s i); rw [M.ht] at this; linarith)
    have : h (0, n) = 0 := by
      have h1 : (⊤ : Submodule ℝ (Eh d)) ≤ LinearMap.ker h := by rw [← sp, Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact h0 i
      exact h1 (show ((0, n) : Eh d) ∈ ⊤ from trivial)
    rw [M.unit] at this; exact one_ne_zero this
  obtain ⟨i, hi⟩ := ex
  have hN : ((0, n) : Eh d) ∈ W := by
    have h1 := W.sub_mem (mem i) (mem (s i))
    have e : ((1, mvd w h n l i) : Eh d) - (1, mvd w h n l (s i)) = ((1 + l) * h (1, w i)) • (0, n) := by
      have e1 : ht l (h (1, w i)) = h (1, w i) := ite_eq_left hi.le
      have e2 : ht l (h (1, w (s i))) = - (l * h (1, w i)) := by rw [M.ht]; unfold ht; rw [ite_eq_right (by linarith)]; ring
      unfold mvd
      rw [e1, e2, M.ht, M.map]
      ext k
      · simp
      · simp; ring
    rw [e] at h1
    have p : 0 < (1 + l) * h (1, w i) := by positivity
    have := W.smul_mem ((1 + l) * h (1, w i))⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ p.ne', one_smul] at this
  rw [eq_top_iff, ← sp, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  have e : ((1, w i) : Eh d) = (1, mvd w h n l i) - (ht l (h (1, w i)) - h (1, w i)) • (0, n) := by
    unfold mvd; rw [hom_add]; abel
  show ((1, w i) : Eh d) ∈ W
  rw [e]
  exact W.sub_mem (mem i) (W.smul_mem _ hN)

/-- STEP 1: for each l > 0 the moved polytope is a realization with the same names -/
noncomputable def moved [Finite V] {v : V → Fin d → ℝ} (w : Real v) {s : V ≃ V} {h : Dual ℝ (Eh d)} {n : Fin d → ℝ} (M : Mirror w.1 s h n) (l : Set.Ioi (0:ℝ)) : Real v :=
  ⟨mvd w.1 h n l, poly_mvd w.2.1 M l.2, fun Z => (w.2.2 Z).trans (by
    rw [show (Equiv.refl V) '' Z = Z by simp]; exact face_mvd_iff M l.2 Z)⟩

theorem moved_one [Finite V] {v : V → Fin d → ℝ} (w : Real v) {s : V ≃ V} {h : Dual ℝ (Eh d)} {n : Fin d → ℝ} (M : Mirror w.1 s h n) :
    moved w M ⟨1, Set.mem_Ioi.2 one_pos⟩ = w := Subtype.ext (mvd_one w.1 h n)

/-- STEP 3: the path is continuous -/
theorem moved_cont [Finite V] {v : V → Fin d → ℝ} (w : Real v) {s : V ≃ V} {h : Dual ℝ (Eh d)} {n : Fin d → ℝ} (M : Mirror w.1 s h n) : Continuous (moved w M) := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  unfold mvd ht
  split_ifs
  · exact continuous_const
  · exact continuous_const.add (((continuous_subtype_val.mul continuous_const).sub continuous_const).smul continuous_const)

end PT4.MirC

open Module MvPolynomial

namespace PT4.MirC

open PU6 (IsPolytope IsFace IsCombIso IsProjIso)

open PT4Fin (Eh hom)

open PT4.G (Real Cls cl coord)

open PT4.GConv (Fac Pos IsSlack)

variable {V : Type} {d : ℕ}

theorem aeval_cont {X ν : Type} [TopologicalSpace X] {co : X → ν → ℝ} (hc : Continuous co) (p : MvPolynomial ν ℚ) : Continuous fun x => aeval (co x) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [aeval_C]; exact continuous_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, aeval_X]; exact hp.mul ((continuous_apply i).comp hc)

/-- two forms that are 0 on a facet are proportional -/
theorem form_prop [Finite V] {v : V → Fin d → ℝ} (w : Real v) (Z : Fac v) {f g : Dual ℝ (Eh d)} (hf : f ≠ 0) (f0 : ∀ i ∈ Z.1, f (1, w.1 i) = 0)
    (g0 : ∀ i ∈ Z.1, g (1, w.1 i) = 0) : ∃ c : ℝ, g = c • f :=
  PT4Fin.form_unique (Submodule.span ℝ (hom w.1 '' Z.1)) (PT4.GConv.rk_fac w.2.1 ⟨Z.1, (PT4.GConv.fac_real w Z.1).2 Z.2⟩) f g hf
    (PT4Fin.zero_on_span _ _ _ f0) (PT4Fin.zero_on_span _ _ _ g0)

/-- STEP 2: the cycle ratio is a well-defined continuous function on the space of the classes -/
theorem ratio [Finite V] {v : V → Fin d → ℝ} (hv : IsPolytope v) {ι : Type} [Fintype ι] (x : ι → V) (A : ι → Fac v) (p : ι ≃ ι)
    (h1 : ∀ i, x i ∉ (A i).1) (h2 : ∀ i, x i ∉ (A (p i)).1) :
    ∃ R : Cls v → ℝ, Continuous R ∧ ∀ (w : Real v) (a : ι → Dual ℝ (Eh d)), (∀ i, a i ≠ 0) → (∀ i, ∀ j ∈ (A i).1, a i (1, w.1 j) = 0) →
      R (cl w) = ∏ i, a i (1, w.1 (x i)) / a (p i) (1, w.1 (x i)) := by
  obtain ⟨s, hs⟩ := PT4.GConv.slack_poly hv
  let m : Real v → V × Fac v → ℝ := fun w q => aeval (coord w) (s q)
  let r : Real v → ℝ := fun w => ∏ i, m w (x i, A i) / m w (x i, A (p i))
  have key : ∀ (w : Real v) (a : ι → Dual ℝ (Eh d)), (∀ i, a i ≠ 0) → (∀ i, ∀ j ∈ (A i).1, a i (1, w.1 j) = 0) →
      r w = ∏ i, a i (1, w.1 (x i)) / a (p i) (1, w.1 (x i)) := fun w a a1 a0 => by
    obtain ⟨hp, k, b, hk, hb⟩ := hs w
    have hb : ∀ i Z, m w (i, Z) = k i * b Z (1, w.1 i) := hb
    have b0 : ∀ i, ∀ j ∈ (A i).1, b (A i) (1, w.1 j) = 0 := fun i j hj => by
      have := hp.zero j (A i) hj
      exact (mul_eq_zero.1 ((hb j (A i)).symm.trans this)).resolve_left (hk j).ne'
    choose c hc using fun i => form_prop w (A i) (a1 i) (a0 i) (b0 i)
    have c0 : ∀ i, c i ≠ 0 := fun i q => by
      have := hp.pos (x i) (A i) (h1 i)
      have e : m w (x i, A i) = 0 := by rw [hb, hc, q]; simp
      exact this.ne' e
    have e : ∀ i, m w (x i, A i) / m w (x i, A (p i)) = c i / c (p i) * (a i (1, w.1 (x i)) / a (p i) (1, w.1 (x i))) := fun i => by
      rw [hb, hb, hc i, hc (p i), mul_div_mul_left _ _ (hk _).ne', div_mul_div_comm]; rfl
    show ∏ i, m w (x i, A i) / m w (x i, A (p i)) = _
    rw [Finset.prod_congr rfl fun i _ => e i, Finset.prod_mul_distrib, Finset.prod_div_distrib, Equiv.prod_comp p c,
      div_self (Finset.prod_ne_zero_iff.2 fun i _ => c0 i), one_mul]
  have inv : ∀ w w' : Real v, IsProjIso w.1 w'.1 (Equiv.refl V) → r w = r w' := fun w w' hw => by
    obtain ⟨g, k, hg⟩ := hw
    obtain ⟨hp, k', b, hk', hb⟩ := hs w'
    have hb : ∀ i Z, m w' (i, Z) = k' i * b Z (1, w'.1 i) := hb
    have b0 : ∀ i, ∀ j ∈ (A i).1, b (A i) (1, w'.1 j) = 0 := fun i j hj => by
      have := hp.zero j (A i) hj
      exact (mul_eq_zero.1 ((hb j (A i)).symm.trans this)).resolve_left (hk' j).ne'
    have b1 : ∀ i, b (A i) (1, w'.1 (x i)) ≠ 0 := fun i q => by
      have := hp.pos (x i) (A i) (h1 i)
      have e : m w' (x i, A i) = 0 := by rw [hb, q, mul_zero]
      exact this.ne' e
    have val : ∀ Z j, (b Z).comp g.toLinearMap (1, w.1 j) = k j * b Z (1, w'.1 j) := fun Z j => by
      show b Z (g (1, w.1 j)) = _
      rw [(hg j).2, map_smul]; rfl
    rw [key w (fun i => (b (A i)).comp g.toLinearMap) (fun i q => ?_) (fun i j hj => by rw [val, b0 i j hj, mul_zero]),
      key w' (fun i => b (A i)) (fun i q => b1 i (by rw [q]; rfl)) b0]
    · exact Finset.prod_congr rfl fun i _ => by rw [val, val, mul_div_mul_left _ _ (hg _).1.ne']
    · have := val (A i) (x i)
      rw [q] at this
      exact mul_ne_zero (hg _).1.ne' (b1 i) this.symm
  have rc : Continuous r := by
    have co : Continuous (coord (v := v)) := continuous_pi fun q => (continuous_apply q.2).comp ((continuous_apply q.1).comp continuous_subtype_val)
    exact continuous_finsetProd _ fun i _ => (aeval_cont co _).div (aeval_cont co _) fun w => ((hs w).1.pos _ _ (h2 i)).ne'
  exact ⟨Quotient.lift r inv, rc.quotient_lift inv, fun w a a1 a0 => key w a a1 a0⟩

/-- STEP 4: -/
theorem escape {X : Type} [TopologicalSpace X] {R : X → ℝ} (hR : Continuous R) {c : Set.Ioi (0:ℝ) → X} (hc : Continuous c) (hu : ∀ C : ℝ, ∃ l, C < R (c l))
    (o : Set.Ioi (0:ℝ)) : (∀ K, IsCompact K → ¬ Set.range c ⊆ K) ∧ ¬ IsCompact (connectedComponent (c o)) := by
  have h1 : ∀ K, IsCompact K → ¬ Set.range c ⊆ K := fun K hK hs => by
    obtain ⟨C, hC⟩ := (hK.image hR).bddAbove
    obtain ⟨l, hl⟩ := hu C
    exact absurd (hC ⟨c l, hs ⟨l, rfl⟩, rfl⟩) (not_le.2 hl)
  have : PreconnectedSpace (Set.Ioi (0:ℝ)) := Subtype.preconnectedSpace isPreconnected_Ioi
  exact ⟨h1, fun h => h1 _ h ((isPreconnected_range hc).subset_connectedComponent ⟨o, rfl⟩)⟩

end PT4.MirC
