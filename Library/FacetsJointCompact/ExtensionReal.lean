/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetsJointCompact.ExtensionDefs
public import Library.TwoFacetsJoint.PairFamily

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

An explicit extension is a realization.
Take a model on which the finitely many explicit functions of the family are regular (`modelEx`). There `facetJoin` (Theorem 5.3) gives one polytope Q(y) that contains the marked facets, and its realization space is the model. The marked facets are the g_j up to one linear bijection. Each facet has a vertex, so the marked facets are different and none is all of Q. For two facets this is `slab_real`.

Notes on the statements. Nothing is said on how to find an extension. No cited theorem.

=== STATEMENTS
* extReal, realModel, pos : An explicit extension is a realization.
-/

/-! # Facets joint compact: extension real

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Jp

open PT4.Dm PT4.Jc PT4.Fp PT4.Jl PT4.Jf PT4.Mf

theorem extReal : ExtReal := by
  intro s _ E H ne J _ J2 V _ L g l K ⟨W, Φ, _, _, x, m, Z, i, f, P, q1, q2, q3, q4, q5⟩
  classical
  have J1 : Nonempty J := Fintype.card_pos_iff.1 (by omega)
  let y00 : Basic E H := ⟨_, ne.some_mem⟩
  -- a model on which the family is regular
  let ix := (W × Fin 5) ⊕ (Φ × Fin 5)
  let τ := Fintype.equivFin ix
  let φ : ix → Basic E H → ℝ := Sum.elim (fun q y => x y q.1 q.2) fun q y => m y q.1 q.2
  obtain ⟨s', _, E', H', θ, -, hθ, hr⟩ := PT4.Jm.modelEx s E H (Fintype.card ix) (fun n => φ (τ.symm n)) fun n => by
    rcases τ.symm n with q | q
    exacts [P.xr q.1 q.2, P.lr q.1 q.2]
  have xr : ∀ w a, Reg E' H' fun y => x (θ y) w a := fun w a => by simpa [φ] using hr (τ (.inl (w, a)))
  have lr : ∀ F a, Reg E' H' fun y => m (θ y) F a := fun F a => by simpa [φ] using hr (τ (.inr (F, a)))
  have ne' : (Basic E' H').Nonempty := ⟨_, (θ.symm ⟨_, ne.some_mem⟩).2⟩
  -- each facet has a vertex
  have nV : ∀ j, Nonempty (V j) := fun j => by
    by_contra h
    rw [not_nonempty_iff] at h
    have k : ∀ y, ∃ c : ℝ, y = c • m y00 (f j) := fun y => (P.pol y00).kf (f j) y fun w hw => by
      obtain ⟨v, -⟩ := (q3 j w).1 ((P.tab y00 _ _).1 hw); exact (h.false v).elim
    obtain ⟨c, hc⟩ := k (Pi.single 0 1)
    obtain ⟨c', hc'⟩ := k (Pi.single 1 1)
    have a0 : 1 = c * m y00 (f j) 0 := by simpa using congrFun hc 0
    have a1 : 0 = c * m y00 (f j) 1 := by simpa using congrFun hc 1
    have b1 : 1 = c' * m y00 (f j) 1 := by simpa using congrFun hc' 1
    rcases mul_eq_zero.1 a1.symm with r | r
    · rw [r, zero_mul] at a0; exact one_ne_zero a0
    · rw [r, mul_zero] at b1; exact one_ne_zero b1
  have fi : ∀ a b, f a = f b → a = b := fun a b h => by
    by_contra n
    obtain ⟨v⟩ := nV a
    have := (q3 a (i a v)).2 ⟨v, rfl⟩
    exact q5 a b n _ this (h ▸ this)
  let Mk : Set Φ := Set.range f
  have mm : ∀ j v, ∃ F ∈ Mk, Z F (i j v) := fun j v => ⟨f j, ⟨j, rfl⟩, (q3 j _).2 ⟨v, rfl⟩⟩
  obtain ⟨U, _, Q, e, ei, r1, r2, r3, r4, r5⟩ := facetJoin s' E' H' ne' W Φ (fun y => x (θ y)) (fun y => m (θ y)) Z (fun y => P.pol _) (fun y => P.tab _) xr lr Mk (by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ w h h'
    by_contra n
    exact q5 a b (fun q => n (q ▸ rfl)) w h h')
  let e0 : ∀ j, V j → U := fun j v => e ⟨i j v, mm j v⟩
  have ei0 : ∀ j, Function.Injective (e0 j) := fun j a b q => q4 j (congrArg Subtype.val (ei q))
  have e01 : ∀ a b, a ≠ b → ∀ v v', e0 a v ≠ e0 b v' := fun a b n v v' q => by
    have q : i a v = i b v' := congrArg Subtype.val (ei q)
    exact q5 a b n _ ((q3 a _).2 ⟨v, rfl⟩) ((q3 b _).2 ⟨v', q⟩)
  have jo : ∀ y0, ∃ Θ : PT4.G.Cls (Q y0) ≃ₜ Basic E' H', PT4.G.Biregular Θ.toEquiv ∧ (∀ (w : PT4.G.Real (Q y0)) (y : Basic E' H'), Θ (PT4.G.cl w) = y ↔ PU6.IsProjIso (Q y) w.1 (Equiv.refl U)) ∧
      ∀ w : PT4.G.Real (Q y0), JointM (g (θ (Θ (PT4.G.cl w)))) w.1 e0 := fun y0 => by
    obtain ⟨Θ, t1, t2, t3⟩ := r5 y0
    refine ⟨Θ, t1, t2, fun w => ?_⟩
    obtain ⟨T, c, hc⟩ := t3 w
    exact ⟨T, fun j v => c ⟨i j v, mm j v⟩, fun j v => ⟨(hc _).1, by rw [(hc _).2, q1]⟩⟩
  have r0 : ∀ j y, PU6.IsFace (Q y) (Set.range (e0 j)) := fun j y => by
    have := r4 (f j) ⟨j, rfl⟩ {a | Z (f j) a} (fun a h => h) (fun v hv => hv (f j) fun a h => h) y
    convert this using 1
    ext u; constructor
    · rintro ⟨v, rfl⟩; exact ⟨_, (q3 j _).2 ⟨v, rfl⟩, rfl⟩
    · rintro ⟨⟨a, ha⟩, h, rfl⟩; obtain ⟨v, rfl⟩ := (q3 j a).1 h; exact ⟨v, rfl⟩
  have n0 : ∀ j, Set.range (e0 j) ≠ Set.univ := fun j q => by
    obtain ⟨k, hk⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card J) j
    obtain ⟨v0⟩ := nV k
    obtain ⟨v, hv⟩ := Set.eq_univ_iff_forall.1 q (e0 k v0); exact e01 _ _ hk.symm _ _ hv
  have sf : ∀ y, ∃ y1, JointM (g y1) (Q y) e0 := fun y => by
    obtain ⟨Θ, -, -, t⟩ := jo y
    exact ⟨_, t ⟨Q y, r1 y, r2 y y⟩⟩
  refine ⟨U, inferInstance, fun y => Q (θ.symm y), e0, s', inferInstance, E', H', θ, hθ, fun u k => ?_, fun y => r1 _, fun y y' => r2 _ _, ei0, e01, fun y j => ?_, fun y j Y => ?_, fun y0 => ?_⟩
  · simpa using r3 u k
  · obtain ⟨y1, T, k, h1⟩ := sf (θ.symm y)
    exact jf_facet (K y1 j) (h1 j) (r0 j _) (n0 j)
  · obtain ⟨y1, T, k, h1⟩ := sf (θ.symm y)
    exact jf_face (K y1 j) (ei0 j) (h1 j) (r0 j _) Y
  · obtain ⟨Θ, t1, t2, t3⟩ := jo (θ.symm y0)
    refine ⟨Θ.trans θ, ⟨Θ, t1, rfl⟩, fun w y => ?_, fun w => t3 w⟩
    rw [← t2]; show θ (Θ _) = y ↔ _; rw [Homeomorph.eq_symm_apply]

/-- "realized" goes down from a model -/
theorem realModel : RealModel := by
  intro s s' _ _ E H E' H' θ hθ J _ V _ L g ⟨U, _, Q, e, s2, _, E2, H2, θ2, h2, q1, q2, q3, q4, q5, q6, q7, q8⟩
  refine ⟨U, inferInstance, fun y => Q (θ.symm y), e, s2, inferInstance, E2, H2, θ2.trans θ, PT4.Jm.isM_trans hθ h2, fun u k => ?_, fun y => q2 _, fun y y' => q3 _ _, q4, q5, fun y => q6 _, fun y => q7 _, fun y0 => ?_⟩
  · simpa using q1 u k
  · obtain ⟨Θ, ⟨Θ', b, t0⟩, t1, t2⟩ := q8 (θ.symm y0)
    refine ⟨Θ.trans θ, ⟨Θ', b, by rw [t0]; rfl⟩, fun w y => ?_, fun w => t2 w⟩
    rw [← t1]; show θ (Θ _) = y ↔ _; rw [Homeomorph.eq_symm_apply]

/-- the forms of an extension are in the position PosM -/
theorem ExtM.pos {S : Type} {F : Set (S → ℝ)} {J : Type} {V : J → Type} {l : J → S → EV 5} {g : S → ∀ j, V j → EV 5} (X : ExtM F l g) (y : S) : PosM (g y) fun j => l j y := by
  obtain ⟨W, Φ, _, _, x, m, Z, e, f, P, q1, q2, q3, q4, q5⟩ := X
  refine ⟨fun j v => ?_, fun i j n v => ?_⟩
  · show l j y ⬝ᵥ _ = 0
    rw [← q1, ← q2, P.tab, q3]; exact ⟨v, rfl⟩
  · show 0 < l i y ⬝ᵥ _
    rw [← q1, ← q2]
    exact pol_pos (P.pol y) fun h => q5 i j n _ ((P.tab y _ _).1 h) ((q3 j _).2 ⟨v, rfl⟩)

end PT4.Jp
