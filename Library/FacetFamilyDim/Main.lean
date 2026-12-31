/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetFamilyDim.OpenStar
public import Library.FacetFamilyDim.Facts
public import Library.FacetFamilyDim.Vertex
public import Library.FacetFamilyDim.Good
public import Library.FacetFamilyDim.FromHost
public import Library.FacetEveryDimension.DenseHost

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
`famHost (r)`: `FamHostR (r + 5)`.

The host lemma for families in R^(r+5) and the end theorem in every dimension.
Let (h0; p0 + c(p0) h0) be a star; h0 is real. Take i with h0 i /= 0, u0 = e_i and h1 = e_i. The map b(p) e = p e - (p e i/h0 i)(h0 - h1) is a linear bijection with b(p + c h0) = b(p) + c h1, and (h1; b(p)) is the image of the star (h0; p) under a linear bijection (`back_iso`). So we look for good stars (h1; .) with h1 rational and the continuous function c' = c b^-1. `starVertR`: vertices, regular for a regular family. `winFactsR`: frame, pins and further vectors for this real star; `rat_frame` makes the frame rational. `parEx`: the numbers of the caps. `oneWin`: near b(p0) there is a point Q1 and rational further vectors such that for each P' near Q1 all stars near P' + c'(P') h1 have one window lattice and the strict conditions. For a family (h y; p y) near such a star the forms P y = b_{h y}(p y) are regular and near, so `hostFam` serves (h1; P y); the bijections are regular in y, so (h y; p y) is served (`FServedR.gl`). The box does not depend on S, N and the family. `famFacetAll`: `famFacet_of_host`.

Notes on the statements. No genericity, no cited theorem, no hypothesis.

=== STATEMENTS
* famFacetAll : A d-polytope is given by the finite list of its vertices in R^d: convex position, affine span R^d, each vertex listed once; the vertices have names. A REALIZATION of a d-polytope v is any d-polytope in R^d with the same names and the same faces (sets of names), not only one near v. Two realizations are in one CLASS if a projective map that is defined on the whole first polytope carries each vertex to the vertex with the same name; reflections are allowed. The CLASS SPACE Cl(v) is the set of the classes of the realizations of v with the quotient topology. A class is OVER a subfield L of R if SOME realization in it has all coordinates in L. A BASIC SET is the set of all points of R^n, n finite, that solve finitely many polynomial equations and finitely many strict polynomial inequalities, all with rational coefficients. A real function on a set with given coordinates is REGULAR OVER Q if it is ONE quotient of two polynomials with rational coefficients in these coordinates and the denominator has no zero on the set. A bijection Th from Cl(v) to a set S of points is REGULAR OVER Q IN BOTH DIRECTIONS if the coordinates of Th(class of w) are regular over Q in the coordinates of the realization w, on the set of ALL realizations w of v, and if there is a choice of a realization in the class of each point y of S whose coordinates are regular over Q in y. A marked FACE of a polytope w with the shape of a polytope G is a list e of vertices of w, one for each name of G, pairwise different, that is the set of all vertices of a face of w, such that this face is projectively equivalent to G, vertex by vertex. "Face" includes the full polytope. A marked FACET is a marked face whose set of names is a maximal proper face of w. THEOREM (`famFacetAll`). Let D >= 3. Let S be a non-empty basic set, and let F(y), y in S, be D-polytopes with one finite set O of names and with the same faces, whose coordinates are regular over Q in y. Let N be a natural number. Then there are a finite set V of more than N names, (D+1)-polytopes Q(y), y in S, with the names V, and a list e of names in V, one for each name in O, such that: (a) all Q(y) have the same faces, and Q(y) and Q(y') are projectively equivalent with identical names exactly if y = y'; (b) every (D+1)-polytope w with the faces of the Q(y) by a bijection s of the names is projectively equivalent by s to Q(y) for exactly one y in S; (c) if such a w is projectively equivalent by s to Q(y), then the list s(e) is a marked facet of w with the shape of F(y); (d) for each y in S and each subfield L of R: some (D+1)-polytope with all coordinates in L is projectively equivalent, with matched names, to Q(y) exactly if all coordinates of y are in L; (e) the coordinates of Q(y) are regular over Q in y; (f) for each y0 in S there is a homeomorphism from Cl(Q(y0)) to S, regular over Q in both directions, that takes the class of w to y exactly if w is projectively equivalent to Q(y) with identical names.
* star_gl : The image of a star under a linear bijection is a star
* back_mat : The bijection of `back_iso` as a matrix
* famHost : The host lemma for families in R^(r+5)
* famHostAll : The same in the form that `famFacet_of_host` takes
-/

/-! # Facet family dim

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology PT4.Ari

namespace PT4.Fdm.W

open PT4.Dm PT4.Dm.W PT4.Fdm

open PT4.Dim (F5 FF Ix one)

open PT4.Fp PT4.Fa

open PT4.Fm (IsRat)

/-- the image of a star under a linear bijection is a star -/
theorem star_gl {μ : ℕ} {I : Type} [Fintype I] {h h' : EV μ} {p p' : I → EV μ} (S : PT4.Dm.Star h' p') (T : EV μ ≃ₗ[ℝ] EV μ) (hh : ∀ y, h ⬝ᵥ y = h' ⬝ᵥ T y) (hp : ∀ e y, p e ⬝ᵥ y = p' e ⬝ᵥ T y) : PT4.Dm.Star h p where
  pt y a b := by
    have := S.pt (T y) (by rw [← hh]; exact a) fun e => by rw [← hp]; exact b e
    exact T.injective (this.trans (map_zero T).symm)
  ind y y0 a b α c hc e := by
    refine S.ind (T y) (fun k => y0 (T.injective (k.trans (map_zero T).symm))) (by rw [← hh]; exact a) (fun e => by rw [← hp]; exact b e) α c (fun e k => hc e (by rw [hp]; exact k)) ?_
    refine dotProduct_eq_zero _ fun z => ?_
    have := congrArg (fun v : EV μ => v ⬝ᵥ T.symm z) e
    simp only [add_dotProduct, sum_dotProduct, smul_dotProduct, zero_dotProduct, hh, hp, LinearEquiv.apply_symm_apply] at this
    simp only [add_dotProduct, sum_dotProduct, smul_dotProduct]; exact this
  fac e := by
    obtain ⟨y, a, b, c⟩ := S.fac e
    exact ⟨T.symm y, by rw [hh, LinearEquiv.apply_symm_apply]; exact a, by rw [hp, LinearEquiv.apply_symm_apply]; exact b, fun e' k => by rw [hp, LinearEquiv.apply_symm_apply]; exact c e' k⟩
  up := by
    obtain ⟨u, a, b⟩ := S.up
    exact ⟨T.symm u, by rw [hh, LinearEquiv.apply_symm_apply]; exact a, fun e => by rw [hp, LinearEquiv.apply_symm_apply]; exact b e⟩

/-- the bijection of `back_iso` as a matrix -/
theorem back_mat {μ : ℕ} {I : Type} {h1 u0 : EV μ} (hu : h1 ⬝ᵥ u0 = 1) (h : EV μ) (hh : h ⬝ᵥ u0 ≠ 0) (p : I → EV μ) :
    (1 + Matrix.vecMulVec u0 (h - h1)).det ≠ 0 ∧ (∀ y, h ⬝ᵥ y = h1 ⬝ᵥ ((1 + Matrix.vecMulVec u0 (h - h1)) *ᵥ y)) ∧ ∀ e y, p e ⬝ᵥ y = back h1 u0 h p e ⬝ᵥ ((1 + Matrix.vecMulVec u0 (h - h1)) *ᵥ y) := by
  have hF : ∀ y, (1 + Matrix.vecMulVec u0 (h - h1)) *ᵥ y = y + ((h - h1) ⬝ᵥ y) • u0 := fun y => by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul]
  have k : (h - h1) ⬝ᵥ u0 = h ⬝ᵥ u0 - 1 := by rw [sub_dotProduct, hu]
  have k1 : ∀ y, (h - h1) ⬝ᵥ ((1 + Matrix.vecMulVec u0 (h - h1)) *ᵥ y) = (h - h1) ⬝ᵥ y * h ⬝ᵥ u0 := fun y => by rw [hF, dotProduct_add, dotProduct_smul, k, smul_eq_mul]; ring
  refine ⟨fun d => ?_, fun y => ?_, fun e y => ?_⟩
  · obtain ⟨y, y0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.2 d
    have a := k1 y
    rw [hy, dotProduct_zero] at a
    have b := (mul_eq_zero.1 a.symm).resolve_right hh
    rw [hF, b, zero_smul, add_zero] at hy; exact y0 hy
  · rw [hF, dotProduct_add, dotProduct_smul, hu, sub_dotProduct, smul_eq_mul]; ring
  · unfold back
    rw [sub_dotProduct, smul_dotProduct, k1, hF, dotProduct_add, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    field_simp; ring

/-- THE HOST LEMMA FOR FAMILIES IN R^(r+5) -/
theorem famHost (r : ℕ) : FamHostR (r + 5) := by
  classical
  intro I _ h0 p0 c hc hs
  have hs : PT4.Dm.Star h0 (thn h0 c p0) := hs
  -- a rational form h1
  obtain ⟨i, hi⟩ : ∃ i, h0 i ≠ 0 := by
    by_contra k; push Not at k
    obtain ⟨u, hu, -⟩ := hs.up
    rw [show h0 = 0 from funext k, zero_dotProduct] at hu; exact lt_irrefl _ hu
  obtain ⟨u0, hu0⟩ : ∃ u0 : EV (r + 5), u0 = Pi.single i 1 := ⟨_, rfl⟩
  have du : ∀ v : EV (r + 5), v ⬝ᵥ u0 = v i := fun v => by rw [hu0, dotProduct_single, mul_one]
  obtain ⟨h1, hh1⟩ : ∃ h1 : EV (r + 5), h1 = Pi.single i 1 := ⟨_, rfl⟩
  have h1i : h1 i = 1 := by rw [hh1, Pi.single_eq_same]
  have hu : h1 ⬝ᵥ u0 = 1 := by rw [du, h1i]
  have r1 : ∀ a, IsRat (h1 a) := fun a => by
    rw [hh1]; by_cases k : a = i
    · rw [k, Pi.single_eq_same]; exact ⟨1, by simp⟩
    · rw [Pi.single_eq_of_ne k]; exact ⟨0, by simp⟩
  have ru : ∀ a, IsRat (u0 a) := fun a => by rw [hu0, ← hh1]; exact r1 a
  -- the bijection b and its inverse
  let b : (I → EV (r + 5)) → I → EV (r + 5) := fun p => back h1 u0 h0 p
  let b' : (I → EV (r + 5)) → I → EV (r + 5) := fun p e => p e - p e i • (h1 - h0)
  have bv : ∀ p e, b p e = p e - (p e i / h0 i) • (h0 - h1) := fun p e => by show p e - _ • _ = _; rw [du, du]
  have cb : Continuous b := continuous_pi fun e => by
    simp only [bv]
    have ci : Continuous fun p : I → EV (r + 5) => p e i := (continuous_apply i).comp (continuous_apply e)
    have c2 : Continuous fun p : I → EV (r + 5) => (p e i / h0 i) • (h0 - h1) := (ci.div_const _).smul continuous_const
    exact (continuous_apply e).sub c2
  have cb' : Continuous b' := continuous_pi fun e => by
    have ci : Continuous fun p : I → EV (r + 5) => p e i := (continuous_apply i).comp (continuous_apply e)
    have c2 : Continuous fun p : I → EV (r + 5) => p e i • (h1 - h0) := ci.smul continuous_const
    exact (continuous_apply e).sub c2
  have bb' : ∀ p, b (b' p) = p := fun p => funext fun e => by
    rw [bv]
    have : b' p e i = p e i * h0 i := by show p e i - p e i * (h1 i - h0 i) = _; rw [h1i]; ring
    rw [this, mul_div_cancel_right₀ _ hi]
    show p e - p e i • (h1 - h0) - p e i • (h0 - h1) = _
    rw [← neg_sub h0 h1, smul_neg]; abel
  have b'b : ∀ p, b' (b p) = p := fun p => funext fun e => by
    show b p e - b p e i • (h1 - h0) = _
    have : b p e i = p e i / h0 i := by
      rw [bv]; show p e i - p e i / h0 i * (h0 i - h1 i) = _; rw [h1i]; field_simp; ring
    rw [this, bv, ← neg_sub h0 h1, smul_neg]; abel
  let c' : (I → EV (r + 5)) → I → ℝ := fun p => c (b' p)
  have bt : ∀ p, b (thn h0 c p) = thn h1 c' (b p) := fun p => funext fun e => by
    show b (thn h0 c p) e = b p e + c (b' (b p)) e • h1
    rw [b'b, bv, bv]
    show p e + c p e • h0 - ((p e i + c p e * h0 i) / h0 i) • (h0 - h1) = _
    rw [add_div, mul_div_cancel_right₀ _ hi, add_smul, smul_sub (c p e)]; abel
  have st : ∀ (h : EV (r + 5)) (_ : h ⬝ᵥ u0 ≠ 0) (p : I → EV (r + 5)), PT4.Dm.Star h p ↔ PT4.Dm.Star h1 (back h1 u0 h p) := fun h hh p => by
    obtain ⟨T, t1, t2⟩ := back_iso hu h hh p
    exact ⟨fun S => star_gl S T.symm (fun y => by rw [t1, LinearEquiv.apply_symm_apply]) fun e y => by rw [t2, LinearEquiv.apply_symm_apply], fun S => star_gl S T t1 t2⟩
  have h0u : h0 ⬝ᵥ u0 ≠ 0 := by rw [du]; exact hi
  have hs1 : PT4.Dm.Star h1 (thn h1 c' (b p0)) := by rw [← bt]; exact (st h0 h0u _).1 hs
  -- vertices, frame, numbers
  obtain ⟨V, _, inc, w, wmod, wc, wr, i1, i2, i3, ev⟩ := starVertR (n := r + 3) (by omega) I h1 (thn h1 c' (b p0)) hs1
  have wc : Continuous w := continuous_pi wc
  have hI : Inc inc := ⟨i1, fun f => by
    obtain ⟨a, ai, ha⟩ := i2 f
    exact ⟨a ⟨0, by omega⟩, a ⟨1, by omega⟩, fun e => by have := congrArg Fin.val (ai e); simp at this, (ha _).2 ⟨_, rfl⟩, (ha _).2 ⟨_, rfl⟩⟩, i3⟩
  have ev : ∀ᶠ P in 𝓝 (thn h1 c' (b p0)), PT4.Dm.Star h1 P ∧ Verts h1 P (w P) inc := ev.mono fun P H => ⟨H.1, ⟨fun f => (H.2.1 f).1, fun f => (H.2.1 f).2.1, fun e f => (H.2.1 f).2.2 e, H.2.2⟩⟩
  obtain ⟨J, _, θr, d, q, W, Δ, G0, sq, Pn, W1, hinr, ocr⟩ := winFactsR r I V h1 (thn h1 c' (b p0)) (w (thn h1 c' (b p0))) inc hs1 ev.self_of_nhds.2 hI
  obtain ⟨θ, Rθ, hin, oc⟩ := rat_frame hinr ocr
  obtain ⟨nb, B, A, Pr⟩ := parEx r J d Pn.sep Pn.s01 W Δ W1
  have hc' : ∀ᶠ P in 𝓝 (b p0), ContinuousAt c' P := by
    have t : Tendsto b' (𝓝 (b p0)) (𝓝 p0) := by have := cb'.tendsto (b p0); rwa [b'b] at this
    exact (t.eventually hc).mono fun P H => H.comp cb'.continuousAt
  rw [mem_closure_iff]
  intro N oN xN
  obtain ⟨Q1, n1, G, aG, hG⟩ := oneWin r I V J θ h1 d q W Δ B nb A Pn Pr hin inc hI w (fun P δ => funext fun f => wmod P δ f) wc c' (b p0) hc' ev G0 oc (b' ⁻¹' N) (oN.preimage cb') (by show b' (b p0) ∈ N; rw [b'b]; exact xN)
  refine ⟨b' Q1, n1, mem_interior_iff_mem_nhds.2 ?_⟩
  have tb : Tendsto b (𝓝 (b' Q1)) (𝓝 Q1) := by have := cb.tendsto (b' Q1); rwa [bb'] at this
  refine (tb.eventually hG).mono fun p' hP => ?_
  show FGoodStarR h0 (thn h0 c p')
  rw [← bt] at hP
  -- one box
  have near : ∀ᶠ x : EV (r + 5) × (I → EV (r + 5)) in 𝓝 (h0, thn h0 c p'), x.1 ⬝ᵥ u0 ≠ 0 ∧ ((PT4.Dm.Star h1 (back h1 u0 x.1 x.2) ∧ Verts h1 (back h1 u0 x.1 x.2) (w (back h1 u0 x.1 x.2)) inc) ∧ OC θ h1 d q W Δ (w (back h1 u0 x.1 x.2)) (back h1 u0 x.1 x.2) G ∧
      SameL (wl d q A (cf θ (w (back h1 u0 x.1 x.2)) (back h1 u0 x.1 x.2) G)) (wl d q A (cf θ (w (b (thn h0 c p'))) (b (thn h0 c p')) G))) := by
    have cB : ContinuousAt (fun x : EV (r + 5) × (I → EV (r + 5)) => back h1 u0 x.1 x.2) (h0, thn h0 c p') := by
      refine continuousAt_pi.2 fun e => ?_
      have c1 : ContinuousAt (fun x : EV (r + 5) × (I → EV (r + 5)) => x.2 e) (h0, thn h0 c p') := ((continuous_apply e).comp continuous_snd).continuousAt
      have c2 : ContinuousAt (fun x : EV (r + 5) × (I → EV (r + 5)) => x.1) (h0, thn h0 c p') := continuousAt_fst
      exact c1.sub (((dot_at c1 continuousAt_const).div (dot_at c2 continuousAt_const) h0u).smul (c2.sub continuousAt_const))
    have c0 : ContinuousAt (fun x : EV (r + 5) × (I → EV (r + 5)) => x.1 ⬝ᵥ u0) (h0, thn h0 c p') := dot_at continuousAt_fst continuousAt_const
    exact (c0.eventually_ne h0u).and (cB.tendsto.eventually hP)
  obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff.1 near
  refine ⟨(st h0 h0u _).2 hP.self_of_nhds.1.1, ε, ε0, fun s _ E H hne N h p rh rp nh np => ?_⟩
  have K := fun y => hε (y := (h y, p y)) (by
    rw [Prod.dist_eq]
    exact max_lt ((dist_pi_lt_iff ε0).2 fun a => nh y a) ((dist_pi_lt_iff ε0).2 fun e => (dist_pi_lt_iff ε0).2 fun a => np y e a))
  have rc : ∀ {x : ℝ}, IsRat x → Reg E H fun _ => x := fun h => PT4.Fm.reg_rat h
  have rP : ∀ e a, Reg E H fun y => back h1 u0 (h y) (p y) e a := fun e a =>
    (rp e a).sub (((Reg.dot (g := fun _ => u0) (fun a => rp e a) fun a => rc (ru a)).div (Reg.dot (g := fun _ => u0) rh fun a => rc (ru a)) fun y => (K y).1).mul ((rh a).sub (rc (r1 a))))
  have S := hostFam θ h1 d q W Δ B nb A Rθ Pn sq Pr hin inc hI E H hne N (fun y => w (back h1 u0 (h y) (p y))) (fun y => back h1 u0 (h y) (p y)) (fun _ => G) (wr r1 s E H _ rP) rP (fun e a => rc (aG e a))
    (fun y => (K y).2.1.1) (fun y => (K y).2.1.2) (fun y => (K y).2.2.1) fun y y' => (K y).2.2.2.trans (K y').2.2.2.symm
  have M := fun y => back_mat hu (h y) (K y).1 (p y)
  refine S.gl (M := fun y => 1 + Matrix.vecMulVec u0 (h y - h1)) (fun y => (M y).1) (fun a a' => ?_) (fun _ => 1) (fun _ _ => 1) (fun _ => _root_.one_pos) (fun _ _ => _root_.one_pos) (fun y z => by rw [one_mul]; exact (M y).2.1 z) fun y e z => by rw [one_mul]; exact (M y).2.2 e z
  show Reg E H fun y => (1 : Matrix (Fin (r + 5)) (Fin (r + 5)) ℝ) a a' + u0 a * (h y a' - h1 a')
  refine Reg.add ?_ ((rc (ru a)).mul ((rh a').sub (rc (r1 a'))))
  rw [Matrix.one_apply]; split_ifs; exacts [Reg.one, Reg.zero]

end PT4.Fdm.W

namespace PT4.Fdm

/-- the same in the form that `famFacet_of_host` takes -/
theorem famHostAll (D : ℕ) (hD : 3 ≤ D) : FamHostR (D + 2) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hD
  exact W.famHost r

/-- THE END THEOREM: families of facets in every dimension D + 1 >= 4 -/
theorem famFacetAll (D : ℕ) (hD : 3 ≤ D) : FamFacet D := famFacet_of_host (by omega) (famHostAll D hD)

end PT4.Fdm
