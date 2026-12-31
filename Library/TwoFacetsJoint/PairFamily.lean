/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoFacetsJoint.SlabPassage

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
`facetPair : FacetPair`. Let S be any non-empty basic set, g_y (type L) and g'_y (type L'), y in S, regular families of 3-polytopes in two hyperplanes of R^5 in the position `Pos2`, and let the frames of ONE pair of corners differ by a finite product of explicit steps. Then there is ONE type of 4-polytopes with two disjoint marked facets of the types L, L', its class space is homeomorphic to S, and in EVERY realization in the class of y the two marked facets have together the joint class of (g_y, g'_y).

Two marked facets over any basic set, the proof.
`pair_slab` with the class of explicit functions gives a family of 4-polytope cones X_y with the two facets g_y, g'_y and explicit coordinates. `ModelEx`: on a model S' of S these finitely many functions are regular. `facetJoin` for X on S' with the two marked facets gives the type, the class space S' and one linear bijection for all marked vertices. The marked lists go to facets: `jf_facet` (a face with vectors of rank 4 is a facet) and `jf_face` (a form q that is >= 0 on the facet plus a large multiple of the form of the facet is >= 0 on all vertices).

Notes on the statements. The half "if" of FACES-TEXT Theorem 1 with "null-homotopic" replaced by `EProd`. No cited theorem, no extra hypothesis.

=== STATEMENTS
* facetPair : Two marked facets over any basic set, the proof. `facetPair : FacetPair`. Let S be any non-empty basic set, g_y (type L) and g'_y (type L'), y in S, regular families of 3-polytopes in two hyperplanes of R^5 in the position `Pos2`, and let the frames of ONE pair of corners differ by a finite product of explicit steps. Then there is ONE type of 4-polytopes with two disjoint marked facets of the types L, L', its class space is homeomorphic to S, and in EVERY realization in the class of y the two marked facets have together the joint class of (g_y, g'_y).
* jf_face : The faces of a marked facet
* jf_facet : a face with vectors of rank 4 is a facet
* slab_real : a slab with regular coordinates on a model gives the 4-polytope type
-/

/-! # Two facets joint: pair family

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Jl

open PT4.Dm PT4.Jc PT4.Fp

open PT4Fin (Eh hom)

section faces

variable {U V : Type} [Fintype U] [Fintype V] {w : U → Fin 4 → ℝ} {e : V → U} {T : Eh 4 ≃ₗ[ℝ] EV 5} {k : V → ℝ} {g : V → EV 5} {L : Set (Set V)}

/-- the faces of a marked facet -/
theorem jf_face (H : Fac3 L g) (ei : Function.Injective e) (hT : ∀ v, 0 < k v ∧ T (hom w (e v)) = k v • g v) (hf : PU6.IsFace w (Set.range e)) (Z : Set V) : PU6.IsFace w (e '' Z) ↔ Z ∈ L := by
  have h1 : ∀ u, 0 < (fun _ : U => (1 : ℝ)) u ∧ T (hom w u) = (fun _ : U => (1 : ℝ)) u • T (hom w u) := fun u => ⟨one_pos, (one_smul ℝ _).symm⟩
  rw [← H.ls, face_x h1]
  constructor
  · rintro ⟨φ, p1, p2⟩
    refine ⟨dv φ, fun v hv => ?_, fun v hv => ?_⟩
    · have := p1 (e v) ⟨v, hv, rfl⟩
      rw [(hT v).2, map_smul, smul_eq_mul] at this
      rw [dv_dot]; exact (mul_eq_zero.1 this).resolve_left (hT v).1.ne'
    · have := p2 (e v) fun ⟨v', hv', q⟩ => hv (ei q ▸ hv')
      rw [(hT v).2, map_smul, smul_eq_mul] at this
      rw [dv_dot]; exact pos_of_mul_pos_right this (hT v).1.le
  · rintro ⟨q, q1, q2⟩
    obtain ⟨φ, p1, p2⟩ := (face_x h1 _).1 hf
    obtain ⟨N, -, N0, hN⟩ := big (univ_cls Unit) (ι := {u // u ∉ Set.range e}) (a := fun _ u => q ⬝ᵥ T (hom w u.1)) (b := fun _ u => φ (T (hom w u.1))) (fun _ => trivial) (fun _ => trivial) fun _ u => p2 u.1 u.2
    have val : ∀ v, (vd q + N () • φ) (T (hom w (e v))) = k v * (q ⬝ᵥ g v) := fun v => by
      rw [LinearMap.add_apply, LinearMap.smul_apply, p1 _ ⟨v, rfl⟩, smul_zero, add_zero, (hT v).2, map_smul]; rfl
    refine ⟨vd q + N () • φ, ?_, fun u hu => ?_⟩
    · rintro _ ⟨v, hv, rfl⟩; rw [val, q1 v hv, mul_zero]
    · by_cases r : u ∈ Set.range e
      · obtain ⟨v, rfl⟩ := r
        rw [val]; exact mul_pos (hT v).1 (q2 v fun hv => hu ⟨v, hv, rfl⟩)
      · exact hN () ⟨u, r⟩

/-- a face with vectors of rank 4 is a facet -/
theorem jf_facet (H : Fac3 L g) (hT : ∀ v, 0 < k v ∧ T (hom w (e v)) = k v • g v) (hf : PU6.IsFace w (Set.range e)) (hn : Set.range e ≠ Set.univ) : PT4Fin.IsFacet w (Set.range e) := by
  have h1 : ∀ u, 0 < (fun _ : U => (1 : ℝ)) u ∧ T (hom w u) = (fun _ : U => (1 : ℝ)) u • T (hom w u) := fun u => ⟨one_pos, (one_smul ℝ _).symm⟩
  obtain ⟨φ, p1, p2⟩ := (face_x h1 _).1 hf
  obtain ⟨u0, h0⟩ := (Set.ne_univ_iff_exists_notMem _).1 hn
  have pu := p2 u0 h0
  have gz : ∀ ψ : Dual ℝ (EV 5), (∀ u ∈ Set.range e, ψ (T (hom w u)) = 0) → Submodule.span ℝ (Set.range g) ≤ LinearMap.ker ψ := fun ψ h => by
    rw [Submodule.span_le]; rintro _ ⟨v, rfl⟩
    have := h _ ⟨v, rfl⟩
    rw [(hT v).2, map_smul, smul_eq_mul] at this
    exact (mul_eq_zero.1 this).resolve_left (hT v).1.ne'
  have φ0 : φ ≠ 0 := fun q => by rw [q] at pu; exact lt_irrefl _ pu
  have r := Module.Dual.finrank_ker_add_one_of_ne_zero φ0
  rw [finrank_fin_fun] at r
  have es : Submodule.span ℝ (Set.range g) = LinearMap.ker φ := Submodule.eq_of_le_of_finrank_eq (gz φ p1) (by rw [H.rk]; omega)
  rw [ext_x h1]
  refine ⟨⟨φ, fun u => ?_, ?_⟩, hn, fun ψ q1 q2 ⟨u1, h1'⟩ u hu => ?_⟩
  · by_cases q : u ∈ Set.range e; exacts [(p1 u q).ge, (p2 u q).le]
  · ext u; exact ⟨p1 u, fun q => by by_contra q'; exact (p2 u q').ne' q⟩
  · by_contra q
    have pos := p2 u q
    refine h1' ?_
    have : T (hom w u1) - (φ (T (hom w u1)) / φ (T (hom w u))) • T (hom w u) ∈ LinearMap.ker ψ := gz ψ q2 (by
      rw [es, LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ pos.ne', sub_self])
    rw [LinearMap.mem_ker, map_sub, map_smul, hu, smul_zero, sub_zero] at this
    exact this

end faces

variable {s s' : Type} {E H : Finset (MvPolynomial s ℚ)} {E' H' : Finset (MvPolynomial s' ℚ)}

/-- a slab with regular coordinates on a model gives the 4-polytope type -/
theorem slab_real [Fintype s'] (ne : (Basic E H).Nonempty) (θ : Basic E' H' ≃ₜ Basic E H) (hθ : IsModel E H E' H' θ) {V V' : Type} [Fintype V] [Fintype V'] [Nonempty V] [Nonempty V'] {L : Set (Set V)} {L' : Set (Set V')}
    {g : Basic E H → V → EV 5} {g' : Basic E H → V' → EV 5} (K : ∀ y, Fac3 L (g y)) (K' : ∀ y, Fac3 L' (g' y))
    {p : Basic E H → EV 5} {B : Basic E H → Fin 4 → EV 5} {h : Basic E H → EV 4} (hB : ∀ y, (Bm (p y) (B y)).det ≠ 0) (z0 : ∀ y v, co (p y) (B y) (g y v) 0 = 0) (z1 : ∀ y v, co (p y) (B y) (g' y v) 0 = h y ⬝ᵥ tl (p y) (B y) (g' y v))
    {F : Set (Basic E H → ℝ)} {W Φ : Type} [Fintype W] [Fintype Φ] {x : Basic E H → W → EV 5} {l : Basic E H → Φ → EV 5} {Z : Φ → W → Prop} {i : V → W} {i' : V' → W} {f0 f1 : Φ}
    (D : SlabD F h (fun y v => tl (p y) (B y) (g y v)) (fun y v => tl (p y) (B y) (g' y v)) x l Z i i' f0 f1) (xr : ∀ w a, Reg E' H' fun y => x (θ y) w a) (lr : ∀ f a, Reg E' H' fun y => l (θ y) f a) :
    RealizedF E H L L' g g' := by
  classical
  have ne' : (Basic E' H').Nonempty := ⟨_, (θ.symm ⟨_, ne.some_mem⟩).2⟩
  have m0 : ∀ v, ∃ F ∈ ({f0, f1} : Set Φ), Z F (i v) := fun v => ⟨f0, .inl rfl, (D.z0 _).2 ⟨v, rfl⟩⟩
  have m1 : ∀ v, ∃ F ∈ ({f0, f1} : Set Φ), Z F (i' v) := fun v => ⟨f1, .inr rfl, (D.z1 _).2 ⟨v, rfl⟩⟩
  have dj : ∀ a, Z f0 a → Z f1 a → False := fun a h h' => by obtain ⟨v, rfl⟩ := (D.z1 a).1 h'; exact D.dj v h
  obtain ⟨U, _, Q, e, ei, q1, q2, q3, q4, q5⟩ := facetJoin s' E' H' ne' W Φ (fun y => x (θ y)) (fun y => l (θ y)) Z (fun y => D.fam.pol _) (fun y => D.fam.tab _) xr lr {f0, f1} (by
    rintro _ (rfl | rfl) _ (rfl | rfl) a h h'
    exacts [rfl, (dj a h h').elim, (dj a h' h).elim, rfl])
  let e0 : V → U := fun v => e ⟨i v, m0 v⟩
  let e1 : V' → U := fun v => e ⟨i' v, m1 v⟩
  have ei0 : Function.Injective e0 := fun a b q => D.i0 (congrArg Subtype.val (ei q))
  have ei1 : Function.Injective e1 := fun a b q => D.i1 (congrArg Subtype.val (ei q))
  have e01 : ∀ v v', e0 v ≠ e1 v' := fun v v' q => by
    have q : i v = i' v' := congrArg Subtype.val (ei q)
    exact D.dj v' ((D.z0 _).2 ⟨v, q.symm⟩)
  have cx : ∀ y v, x y (i v) = coE (hB y) (g y v) := fun y v => by
    rw [D.x0]; show _ = co (p y) (B y) (g y v); rw [← up_eta (co (p y) (B y) (g y v)), z0]; rfl
  have cx' : ∀ y v, x y (i' v) = coE (hB y) (g' y v) := fun y v => by
    rw [D.x1]; show _ = co (p y) (B y) (g' y v); rw [← up_eta (co (p y) (B y) (g' y v)), z1]; rfl
  have jo : ∀ y0, ∃ Θ : PT4.G.Cls (Q y0) ≃ₜ Basic E' H', PT4.G.Biregular Θ.toEquiv ∧ (∀ (w : PT4.G.Real (Q y0)) (y : Basic E' H'), Θ (PT4.G.cl w) = y ↔ PU6.IsProjIso (Q y) w.1 (Equiv.refl U)) ∧
      ∀ w : PT4.G.Real (Q y0), JointF (g (θ (Θ (PT4.G.cl w)))) (g' (θ (Θ (PT4.G.cl w)))) w.1 e0 e1 := fun y0 => by
    obtain ⟨Θ, t1, t2, t3⟩ := q5 y0
    refine ⟨Θ, t1, t2, fun w => ?_⟩
    obtain ⟨T, c, hc⟩ := t3 w
    refine ⟨T.trans (coE (hB (θ (Θ (PT4.G.cl w))))).symm, fun v => c ⟨i v, m0 v⟩, fun v => c ⟨i' v, m1 v⟩, fun v => ⟨(hc _).1, ?_⟩, fun v => ⟨(hc _).1, ?_⟩⟩
    · rw [LinearEquiv.trans_apply, (hc _).2, map_smul, cx, LinearEquiv.symm_apply_apply]
    · rw [LinearEquiv.trans_apply, (hc _).2, map_smul, cx', LinearEquiv.symm_apply_apply]
  have r0 : ∀ y, PU6.IsFace (Q y) (Set.range e0) := fun y => by
    have := q4 f0 (.inl rfl) {a | Z f0 a} (fun a h => h) (fun v hv => hv f0 fun a h => h) y
    convert this using 1
    ext u; constructor
    · rintro ⟨v, rfl⟩; exact ⟨_, (D.z0 _).2 ⟨v, rfl⟩, rfl⟩
    · rintro ⟨⟨a, ha⟩, h, rfl⟩; obtain ⟨v, rfl⟩ := (D.z0 a).1 h; exact ⟨v, rfl⟩
  have r1 : ∀ y, PU6.IsFace (Q y) (Set.range e1) := fun y => by
    have := q4 f1 (.inr rfl) {a | Z f1 a} (fun a h => h) (fun v hv => hv f1 fun a h => h) y
    convert this using 1
    ext u; constructor
    · rintro ⟨v, rfl⟩; exact ⟨_, (D.z1 _).2 ⟨v, rfl⟩, rfl⟩
    · rintro ⟨⟨a, ha⟩, h, rfl⟩; obtain ⟨v, rfl⟩ := (D.z1 a).1 h; exact ⟨v, rfl⟩
  have n0 : Set.range e0 ≠ Set.univ := fun q => by
    obtain ⟨v, hv⟩ := Set.eq_univ_iff_forall.1 q (e1 (Classical.arbitrary V')); exact e01 _ _ hv
  have n1 : Set.range e1 ≠ Set.univ := fun q => by
    obtain ⟨v, hv⟩ := Set.eq_univ_iff_forall.1 q (e0 (Classical.arbitrary V)); exact e01 _ _ hv.symm
  have sf : ∀ y, ∃ y1, JointF (g y1) (g' y1) (Q y) e0 e1 := fun y => by
    obtain ⟨Θ, -, -, t⟩ := jo y
    exact ⟨_, t ⟨Q y, q1 y, q2 y y⟩⟩
  refine ⟨U, inferInstance, fun y => Q (θ.symm y), e0, e1, s', inferInstance, E', H', θ, hθ, fun u k => ?_, fun y => q1 _, fun y y' => q2 _ _, ei0, ei1, e01, fun y => ?_, fun y Z => ?_, fun y Z => ?_, fun y0 => ?_⟩
  · simpa using q3 u k
  · obtain ⟨y1, T, k, k', h1, h2⟩ := sf (θ.symm y)
    exact ⟨jf_facet (K y1) h1 (r0 _) n0, jf_facet (K' y1) h2 (r1 _) n1⟩
  · obtain ⟨y1, T, k, k', h1, h2⟩ := sf (θ.symm y)
    exact jf_face (K y1) ei0 h1 (r0 _) Z
  · obtain ⟨y1, T, k, k', h1, h2⟩ := sf (θ.symm y)
    exact jf_face (K' y1) ei1 h2 (r1 _) Z
  · obtain ⟨Θ, t1, t2, t3⟩ := jo (θ.symm y0)
    refine ⟨Θ.trans θ, ⟨Θ, t1, rfl⟩, fun w y => ?_, fun w => t3 w⟩
    rw [← t2]; show θ (Θ _) = y ↔ _; rw [Homeomorph.eq_symm_apply]

/-- TWO MARKED FACETS -/
theorem facetPair : FacetPair := by
  intro s _ E H ne V V' _ _ L L' g g' gr gr' K K' st
  classical
  have hF := expl_cls E H
  have nV : Nonempty V := by obtain ⟨-, -, a, -⟩ := st; exact ⟨a⟩
  have nV' : Nonempty V' := by obtain ⟨-, -, -, -, -, -, -, -, a, -⟩ := st; exact ⟨a⟩
  obtain ⟨p, B, h, hB, z0, z1, W, Φ, _, _, x, l, Z, i, i', f0, f1, D⟩ := pair_slab hF (fun v a => .reg (gr v a)) (fun v a => .reg (gr' v a)) K K' st
  let ix := (W × Fin 5) ⊕ (Φ × Fin 5)
  let σ := Fintype.equivFin ix
  let f : ix → Basic E H → ℝ := Sum.elim (fun q y => x y q.1 q.2) fun q y => l y q.1 q.2
  obtain ⟨s', _, E', H', θ, -, hθ, hr⟩ := PT4.Jm.modelEx s E H (Fintype.card ix) (fun n => f (σ.symm n)) fun n => by
    rcases σ.symm n with q | q
    exacts [D.fam.xr q.1 q.2, D.fam.lr q.1 q.2]
  refine slab_real ne θ hθ K K' hB z0 z1 D (fun w a => ?_) fun F a => ?_
  · simpa [f] using hr (σ (.inl (w, a)))
  · simpa [f] using hr (σ (.inr (F, a)))

end PT4.Jl
