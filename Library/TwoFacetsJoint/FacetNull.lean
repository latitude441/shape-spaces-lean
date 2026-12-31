/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoFacetsJoint.GlFlags
public import Library.TwoPolygonsJointAll.OnlyIf

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The half "only if" for two marked facets, every S: `facetNull`.

(1) A face of the facet is given by a form q; add a large multiple of the form of the facet. {a, b} is the intersection of A and A'. (2) `frame_ex` gives the forms l1, l2, the two corners and M. Let p_v = v/l1(v) on the first facet, p'_v = v/l2(v) on the second one.
(3) `corner_side` joins the matrix of the face sums of the first flag to U = (p_a, p_b - p_a, p_c - p_a, p_d - p_a, p_a + p'_a'), and that of the second flag to U' in the same way; the last columns are equal at all times. The two flags are joined by adjacent flags (`flags_rel`); `move` carries the relation to the time 1: U' = U C, with C joined to a constant diagonal matrix.
(4) The frame relation v'_j = sum_i M_ij v_i and p'_a' = -p_a + (p_a + p'_a') say U' = U Dm(M). So C = Dm M, and `null_gl3` ends the proof. (5) Explicit functions are continuous with semialgebraic graphs (`expl_sa`, `ExplI.df`).

Notes on the statements. `FacetNull` is imported and not changed. One constant matrix serves all components of S. No cited theorem.

=== STATEMENTS
* facetNull, fc_im, cor_flag, fac_null : The half "only if" for two marked facets, every S: `facetNull`.
* chn_fl : Six faces in a chain are a flag
* fac_pos : The position of two disjoint facets
-/

/-! # Two facets joint: facet null

An extract: this file holds only a part of the declarations of a larger file. -/

open Matrix unitInterval Module PT4.Ari

namespace PT4.Jk

open PT4.GConv (Vf rk vf_univ face_rk_lt isFace_vf vf_empty rk_univ)

open PT4.Au (Fl)

open PT4.Jc PT4.Jl PT4.Dm PT4.Fp PT4.Jf

open PT4Fin (Eh hom)

open PT4.Jo (M5 Ok colM col_mul vf_form Chn flw)

section one

variable {U V : Type} [Fintype U]

/-- the linear map with ve p = J (1, p) -/
noncomputable def J5 : Eh 4 ≃ₗ[ℝ] EV 5 := Fin.consLinearEquiv ℝ fun _ : Fin 5 => ℝ

omit [Fintype U] in
theorem j5_ve (w : U → Fin 4 → ℝ) (u : U) : J5 (hom w u) = ve (w u) := by
  funext i; fin_cases i <;> rfl

theorem vf_ve (w : U → Fin 4 → ℝ) (Z : Set U) : Vf (fun u => ve (w u)) Z ↔ PU6.IsFace w Z := by
  rw [isFace_vf, ← PT4.Jo.vf_lin J5]
  exact iff_of_eq (congrArg (fun q => Vf q Z) (funext fun u => (j5_ve w u).symm))

theorem vf_dot {x : U → EV 5} {Z : Set U} : Vf x Z ↔ ∃ n : EV 5, (∀ v ∈ Z, n ⬝ᵥ x v = 0) ∧ ∀ v, v ∉ Z → 0 < n ⬝ᵥ x v :=
  ⟨fun h => vf_form h, fun ⟨n, a, b⟩ => ⟨dotProductEquiv ℝ (Fin 5) n, fun i hi => a i hi, fun i hi => b i hi⟩⟩

omit [Fintype U] in
theorem vf_inter {x : U → EV 5} {A B : Set U} (hA : Vf x A) (hB : Vf x B) : Vf x (A ∩ B) := by
  obtain ⟨p, p1, p2⟩ := hA
  obtain ⟨q, q1, q2⟩ := hB
  have np : ∀ i, 0 ≤ p (x i) := fun i => by by_cases h : i ∈ A; exacts [(p1 i h).ge, (p2 i h).le]
  have nq : ∀ i, 0 ≤ q (x i) := fun i => by by_cases h : i ∈ B; exacts [(q1 i h).ge, (q2 i h).le]
  refine ⟨p + q, fun i hi => ?_, fun i hi => ?_⟩
  · show p (x i) + q (x i) = 0; rw [p1 i hi.1, q1 i hi.2, add_zero]
  · show 0 < p (x i) + q (x i)
    by_cases h : i ∈ A
    · exact add_pos_of_nonneg_of_pos (np i) (q2 i fun h' => hi ⟨h, h'⟩)
    · exact add_pos_of_pos_of_nonneg (p2 i h) (nq i)

/-- the faces of a marked facet are the faces of the polytope in it -/
theorem fc_im {w : U → Fin 4 → ℝ} {e : V → U} (inj : Function.Injective e) (hF : PU6.IsFace w (Set.range e)) (Z : Set V) : PT4.Jl.Fc (fun v => ve (w (e v))) Z ↔ PU6.IsFace w (e '' Z) := by
  rw [← vf_ve]
  constructor
  · rintro ⟨q, q1, q2⟩
    obtain ⟨n, n1, n2⟩ := vf_dot.1 ((vf_ve w _).2 hF)
    obtain ⟨N, -, N0, hN⟩ := big (univ_cls Unit) (ι := {u : U // u ∉ Set.range e}) (a := fun _ u => q ⬝ᵥ ve (w u.1)) (b := fun _ u => n ⬝ᵥ ve (w u.1)) (fun _ => trivial) (fun _ => trivial) fun _ u => n2 _ u.2
    refine vf_dot.2 ⟨q + N () • n, ?_, fun u hu => ?_⟩
    · rintro _ ⟨v, hv, rfl⟩
      rw [add_dotProduct, smul_dotProduct, q1 v hv, n1 _ ⟨v, rfl⟩, smul_zero, add_zero]
    · rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
      by_cases h : u ∈ Set.range e
      · obtain ⟨v, rfl⟩ := h
        rw [n1 _ ⟨v, rfl⟩, mul_zero, add_zero]
        exact q2 v fun hv => hu ⟨v, hv, rfl⟩
      · exact hN () ⟨u, h⟩
  · intro h
    obtain ⟨n, n1, n2⟩ := vf_dot.1 h
    exact ⟨n, fun v hv => n1 _ ⟨v, hv, rfl⟩, fun v hv => n2 _ fun ⟨v', h', q⟩ => hv (inj q ▸ h')⟩

omit [Fintype U] in
/-- six faces in a chain are a flag -/
theorem chn_fl {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {x : U → E} (h5 : rk x Set.univ = 5) {f : ℕ → Set U} (hf : ∀ i < 5, Vf x (f i) ∧ f i ⊂ f (i + 1)) (hu : ∀ i, 5 ≤ i → f i = Set.univ) : Fl x 5 f := by
  have st : ∀ i < 5, rk x (f i) < rk x (f (i + 1)) := fun i hi => face_rk_lt (hf i hi).1 (hf i hi).2
  have s0 := st 0 (by omega); have s1 := st 1 (by omega); have s2 := st 2 (by omega); have s3 := st 3 (by omega); have s4 := st 4 (by omega)
  have e5 : rk x (f (4 + 1)) = 5 := by rw [hu _ le_rfl, h5]
  refine ⟨fun i hi => ⟨(hf i hi).1, (hf i hi).2, ?_⟩, hu⟩
  simp only [zero_add, Nat.reduceAdd] at s0 s1 s2 s3 s4 e5
  interval_cases i <;> simp only [zero_add, Nat.reduceAdd] <;> omega

/-- the flag of a corner of a marked facet -/
theorem cor_flag {w : U → Fin 4 → ℝ} (hw : PU6.IsPolytope w) {e : V → U} (inj : Function.Injective e) (hF : PU6.IsFace w (Set.range e)) {u : U} (hu : u ∉ Set.range e) {L : Set (Set V)} (hL : ∀ Z ∈ L, PU6.IsFace w (e '' Z))
    {a b c d : V} {A B : Ft L} (C : Cor (fun (f : Ft L) v => v ∈ f.1) a b c d A B) :
    ∃ f, Fl (hom w) 5 f ∧ f 0 = ∅ ∧ e a ∈ f 1 ∧ e b ∈ f 2 ∧ e b ∉ f 1 ∧ e c ∈ f 3 ∧ e c ∉ f 2 ∧ e d ∈ f 4 ∧ e d ∉ f 3 ∧ u ∉ f 4 := by
  have ab : e a ≠ e b := fun q => C.eb.1 (inj q).symm
  have ac : e a ≠ e c := fun q => C.ec.1 (inj q).symm
  have bc : e b ≠ e c := fun q => C.bc (inj q)
  have dA : e d ∉ e '' A.1 := by
    rintro ⟨v, hv, q⟩
    have hv : d ∈ A.1 := inj q ▸ hv
    rcases C.inA d C.ed hv with h | h
    exacts [C.bd h.symm, C.cd h.symm]
  have eAB : e '' A.1 ∩ e '' B.1 = {e a, e b} := by
    ext v; constructor
    · rintro ⟨⟨v, h1, rfl⟩, ⟨v', h2, q⟩⟩
      have h2 : v ∈ B.1 := inj q ▸ h2
      rcases C.eb.2 v (fun f g g' => by rcases C.two f g g' with r | r <;> rw [r]; exacts [h1, h2]) with r | r
      · exact .inl (by rw [r])
      · exact .inr (by rw [r]; rfl)
    · rintro (rfl | rfl)
      exacts [⟨⟨a, C.Aa, rfl⟩, ⟨a, C.Ba, rfl⟩⟩, ⟨⟨b, C.Ab, rfl⟩, ⟨b, C.Bb, rfl⟩⟩]
  have fA := hL _ A.2.1
  have fB := hL _ B.2.1
  have fe : PU6.IsFace w {e a, e b} := by
    rw [← vf_ve] at fA fB ⊢; rw [← eAB]; exact vf_inter fA fB
  let f : ℕ → Set U := fun i => match i with
    | 0 => ∅ | 1 => {e a} | 2 => {e a, e b} | 3 => e '' A.1 | 4 => Set.range e | _ => Set.univ
  have b1 : e b ∉ ({e a} : Set U) := fun q => ab q.symm
  have c2 : e c ∉ ({e a, e b} : Set U) := by rintro (q | q); exacts [ac q.symm, bc q.symm]
  have s1 : ({e a} : Set U) ⊆ {e a, e b} := fun v hv => .inl hv
  refine ⟨f, chn_fl (rk_univ hw) (fun i hi => ?_) (fun i hi => ?_), rfl, rfl, .inr rfl, b1, ⟨c, C.Ac, rfl⟩, c2, ⟨d, rfl⟩, dA, hu⟩
  · match i, hi with
    | 0, _ => exact ⟨vf_empty w, Set.empty_ssubset.2 (Set.singleton_nonempty _)⟩
    | 1, _ => exact ⟨(isFace_vf w _).1 (PT4Fin.face_vertex w hw.2 _), (Set.ssubset_iff_of_subset s1).2 ⟨e b, .inr rfl, b1⟩⟩
    | 2, _ => exact ⟨(isFace_vf w _).1 fe, (Set.ssubset_iff_of_subset (by rintro _ (rfl | rfl); exacts [⟨a, C.Aa, rfl⟩, ⟨b, C.Ab, rfl⟩])).2 ⟨e c, ⟨c, C.Ac, rfl⟩, c2⟩⟩
    | 3, _ => exact ⟨(isFace_vf w _).1 fA, (Set.ssubset_iff_of_subset (Set.image_subset_range _ _)).2 ⟨e d, ⟨d, rfl⟩, dA⟩⟩
    | 4, _ => exact ⟨(isFace_vf w _).1 hF, (Set.ssubset_iff_of_subset (Set.subset_univ _)).2 ⟨u, trivial, hu⟩⟩
  · match i, hi with
    | i + 5, _ => rfl

/-- the position of two disjoint facets -/
theorem fac_pos {V' : Type} {w : U → Fin 4 → ℝ} {e : V → U} {e' : V' → U} (hd : ∀ v v', e v ≠ e' v') (h : PU6.IsFace w (Set.range e)) (h' : PU6.IsFace w (Set.range e')) : ∃ l1 l2, Pos2 (fun v => ve (w (e v))) (fun v => ve (w (e' v))) l1 l2 := by
  obtain ⟨n, n1, n2⟩ := vf_dot.1 ((vf_ve w _).2 h)
  obtain ⟨m, m1, m2⟩ := vf_dot.1 ((vf_ve w _).2 h')
  exact ⟨m, n, fun v => m2 _ fun ⟨v', q⟩ => hd v v' q.symm, fun v => n1 _ ⟨v, rfl⟩, fun v => m1 _ ⟨v, rfl⟩, fun v => n2 _ fun ⟨v', q⟩ => hd v' v q⟩

/-- the marked facets as cones -/
theorem fac_ve {V' : Type} [Fintype V] [Fintype V'] {w : U → Fin 4 → ℝ} (hw : PU6.IsPolytope w) {e : V → U} {e' : V' → U} (ie : Function.Injective e) (ie' : Function.Injective e') (hd : ∀ v v', e v ≠ e' v') (h : PT4Fin.IsFacet w (Set.range e)) (h' : PT4Fin.IsFacet w (Set.range e'))
    {L : Set (Set V)} {L' : Set (Set V')} (hL : ∀ Z, PT4.Jl.Fc (fun v => ve (w (e v))) Z ↔ Z ∈ L) (hL' : ∀ Z, PT4.Jl.Fc (fun v => ve (w (e' v))) Z ↔ Z ∈ L') : Fac3 L (fun v => ve (w (e v))) ∧ Fac3 L' (fun v => ve (w (e' v))) := by
  have sys : IsSys (fun v => ve (w (e v))) fun v => ve (w (e' v)) := ⟨U, inferInstance, w, e, e', hw, ie, ie', hd, h, h', J5, fun _ => 1, fun _ => 1, fun v => ⟨one_pos, by rw [one_smul]; exact j5_ve _ _⟩, fun v => ⟨one_pos, by rw [one_smul]; exact j5_ve _ _⟩⟩
  have k := sys_fac sys
  have k' := sys_fac sys.symm
  exact ⟨⟨k.rk, k.pt, k.vt, hL⟩, ⟨k'.rk, k'.pt, k'.vt, hL'⟩⟩

end one

/-! ## 2. The theorem in a class -/
/-- **THE FRAME MAP OF TWO MARKED FACETS IS NULL-HOMOTOPIC, IN THE CLASS** -/
theorem fac_null {S : Type} [Nonempty S] {G : Set (I × S → ℝ)} (hG : HCls G) {U : Type} [Fintype U] {Q : S → U → Fin 4 → ℝ} (hQ : ∀ u, VF (bc G) fun y => ve (Q y u)) (hP : ∀ y, PU6.IsPolytope (Q y)) (hC : ∀ y y', PU6.IsCombIso (Q y) (Q y') (Equiv.refl U))
    {V V' : Type} [Fintype V] [Fintype V'] {L : Set (Set V)} {L' : Set (Set V')} {e : V → U} {e' : V' → U} (ie : Function.Injective e) (ie' : Function.Injective e') (hd : ∀ v v', e v ≠ e' v')
    (hF : ∀ y, PT4Fin.IsFacet (Q y) (Set.range e) ∧ PT4Fin.IsFacet (Q y) (Set.range e')) (hL : ∀ y Z, PT4.Jl.Fc (fun v => ve (Q y (e v))) Z ↔ Z ∈ L) (hL' : ∀ y Z, PT4.Jl.Fc (fun v => ve (Q y (e' v))) Z ↔ Z ∈ L') :
    NFr (bc G) G L L' (fun y v => ve (Q y (e v))) fun y v => ve (Q y (e' v)) := by
  obtain ⟨y0⟩ := ‹Nonempty S›
  have ny : Nonempty S := ⟨y0⟩
  have K := fun y => fac_ve (hP y) ie ie' hd (hF y).1 (hF y).2 (hL y) (hL' y)
  obtain ⟨l1, l2, a, b, c, d, A, B, a', b', c', d', A', B', M, r1, r2, ps, C, C', -, -, rel⟩ := frame_ex hG.bc (fun v => hQ (e v)) (fun v => hQ (e' v)) (fun y => (K y).1) (fun y => (K y).2) fun y => fac_pos hd (hF y).1.1 (hF y).2.1
  refine ⟨l1, l2, a, b, c, d, A, B, a', b', c', d', A', B', M, r1, r2, ps, C, C', rel, ?_⟩
  let x : S → U → EV 5 := fun y u => ve (Q y u)
  have hV : ∀ y Z, Vf (x y) Z ↔ Vf (hom (Q y0)) Z := fun y Z => by
    have := hC y y0 Z
    rw [show (Equiv.refl U) '' Z = Z by simp] at this
    exact (vf_ve _ _).trans (this.trans (isFace_vf _ _))
  obtain ⟨f, F, f0, f1, f2, f3, f4, f5, f6, f7, f8⟩ := cor_flag (hP y0) ie (hF y0).1.1 (u := e' a') (fun ⟨v, q⟩ => hd _ _ q) (fun Z hZ => (fc_im ie (hF y0).1.1 Z).1 ((hL y0 Z).2 hZ)) C
  obtain ⟨g, F', g0, g1, g2, g3, g4, g5, g6, g7, g8⟩ := cor_flag (hP y0) ie' (hF y0).2.1 (u := e a) (fun ⟨v, q⟩ => hd _ _ q.symm) (fun Z hZ => (fc_im ie' (hF y0).2.1 Z).1 ((hL' y0 Z).2 hZ)) C'
  let p : V → S → EV 5 := fun v y => nr (l1 y) (fun v => ve (Q y (e v))) v
  let q : V' → S → EV 5 := fun v y => nr (l2 y) (fun v => ve (Q y (e' v))) v
  have cp : ∀ v, VF (bc G) (p v) := fun v => CV.smul hG.bc (hG.bc.inv _ (CV.dot hG.bc r1 (hQ (e v))) fun y => ((ps y).a1 v).ne') (hQ (e v))
  have cq : ∀ v, VF (bc G) (q v) := fun v => CV.smul hG.bc (hG.bc.inv _ (CV.dot hG.bc r2 (hQ (e' v))) fun y => ((ps y).b2 v).ne') (hQ (e' v))
  have kp : ∀ v y, ∃ k : ℝ, 0 < k ∧ p v y = k • x y (e v) := fun v y => ⟨_, inv_pos.2 ((ps y).a1 v), rfl⟩
  have kq : ∀ v y, ∃ k : ℝ, 0 < k ∧ q v y = k • x y (e' v) := fun v y => ⟨_, inv_pos.2 ((ps y).b2 v), rfl⟩
  obtain ⟨X, a1, a2, a3, a4, a5⟩ := corner_side hG hQ (fun y => fl_chn hV F y) f1 f2 f3 f4 f5 f6 f7 f8 f0 (cp a) (cp b) (cp c) (cp d) (cq a') (kp a) (kp b) (kp c) (kp d) (kq a')
  obtain ⟨Y, b1, b2, b3, b4, b5⟩ := corner_side hG hQ (fun y => fl_chn hV F' y) g1 g2 g3 g4 g5 g6 g7 g8 g0 (cq a') (cq b') (cq c') (cq d') (cp a) (kq a') (kq b') (kq c') (kq d') (kp a)
  have R0 : Rel G (fun y => X (0, y)) fun y => Y (0, y) := by
    simp only [a3, b3]
    exact flags_rel hG hQ hV (vf_empty _) (rk_univ (hP y0)) F F'
  obtain ⟨D, nD, eD⟩ := move hG a1 b1 a2 b2 (fun z i => by rw [a4, b4, F.2 5 le_rfl, F'.2 5 le_rfl, add_comm (p a z.2)]) R0
  have eM : ∀ y, Y (1, y) = X (1, y) * Dm (M y) := fun y => by
    rw [a5, b5]
    refine Matrix.ext_col fun j => ?_
    have cl : (colM ![p a y, p b y - p a y, p c y - p a y, p d y - p a y, p a y + q a' y] * Dm (M y)).col j = Dm (M y) 0 j • p a y + Dm (M y) 1 j • (p b y - p a y) + Dm (M y) 2 j • (p c y - p a y) + Dm (M y) 3 j • (p d y - p a y) + Dm (M y) 4 j • (p a y + q a' y) := by
      funext i
      show (colM _ * _) i j = _
      rw [col_mul, Fin.sum_univ_five]; rfl
    rw [cl]
    have r : ∀ j, frm (l2 y) (fun v => ve (Q y (e' v))) a' b' c' d' j = M y 0 j • (p b y - p a y) + M y 1 j • (p c y - p a y) + M y 2 j • (p d y - p a y) := fun j => (rel y j).trans (by rw [Fin.sum_univ_three]; rfl)
    fin_cases j
    · show q a' y = (-1 : ℝ) • p a y + (0 : ℝ) • _ + (0 : ℝ) • _ + (0 : ℝ) • _ + (1 : ℝ) • (p a y + q a' y); module
    · show q b' y - q a' y = (0 : ℝ) • p a y + M y 0 0 • _ + M y 1 0 • _ + M y 2 0 • _ + (0 : ℝ) • (p a y + q a' y)
      refine (r 0).trans ?_; module
    · show q c' y - q a' y = (0 : ℝ) • p a y + M y 0 1 • _ + M y 1 1 • _ + M y 2 1 • _ + (0 : ℝ) • (p a y + q a' y)
      refine (r 1).trans ?_; module
    · show q d' y - q a' y = (0 : ℝ) • p a y + M y 0 2 • _ + M y 1 2 • _ + M y 2 2 • _ + (0 : ℝ) • (p a y + q a' y)
      refine (r 2).trans ?_; module
    · show q a' y + p a y = (0 : ℝ) • p a y + (0 : ℝ) • _ + (0 : ℝ) • _ + (0 : ℝ) • _ + (1 : ℝ) • (p a y + q a' y); module
  refine null_gl3 hG ?_
  rwa [show (fun y => Dm (M y)) = D from funext fun y => ?_]
  have hU := isUnit_iff_ne_zero.2 (a2 (1, y))
  have e : X (1, y) * Dm (M y) = X (1, y) * D y := (eM y).symm.trans (eD y)
  calc _ = (X (1, y))⁻¹ * (X (1, y) * Dm (M y)) := by rw [← Matrix.mul_assoc, nonsing_inv_mul _ hU, one_mul]
    _ = _ := by rw [e, ← Matrix.mul_assoc, nonsing_inv_mul _ hU, one_mul]

variable {s : Type} {E H : Finset (MvPolynomial s ℚ)}

theorem explI_csG [Finite s] : {g | ExplI E H g} ⊆ CsG (Basic E H) := fun g h => by
  rw [csG_eq (basic_dn E H)]
  obtain ⟨g', a, b⟩ := ExplI.df h
  exact ⟨ExplI.cont h, g', a, b⟩

theorem bc_csF : bc {g | ExplI E H g} ⊆ CsF (Basic E H) := fun _ h => ⟨expl_cont (bc_iff.1 h), expl_sa (bc_iff.1 h)⟩

/-- **`FacetNull`** -/
theorem facetNull : FacetNull := by
  intro s _ E H ne U _ Q hQ hP hC V V' _ _ L L' e e' ie ie' hd hF hL hL'
  have : Nonempty (Basic E H) := ne.to_subtype
  refine NFr.mono bc_csF explI_csG (fac_null (explI_cls E H) (fun u i => ?_) hP hC ie ie' hd hF hL hL')
  refine bc_iff.2 ?_
  fin_cases i
  exacts [.con isAlgebraic_one, .reg (hQ u 0), .reg (hQ u 1), .reg (hQ u 2), .reg (hQ u 3)]

end PT4.Jk
