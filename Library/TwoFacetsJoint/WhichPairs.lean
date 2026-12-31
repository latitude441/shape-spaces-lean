/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoFacetsJoint.PairFamily
public import Library.FacetK.Conf

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Two marked facets, the possible joint classes.
Only if: the two facet forms. If: `slab_pt` (S = one point, any two bodies are the ends of a slab) in the coordinates; the cone of the slab is a cone over a 4-polytope. Rank of a facet: the forms that are 0 on it are the multiples of one form.

Notes on the statements. This is (1.1) of SCOPE-v2 for two facets with the sides of the hyperplanes. No cited theorem.

=== STATEMENTS
* sysIff, sys_fac : Two marked facets, the possible joint classes.
-/

/-! # Two facets joint: which pairs

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Jl

open PT4.Dm PT4.Jc PT4.Fp PT4.Fdm

open PT4Fin (Eh hom)

/-! ## 1. One point: only the position of the hyperplanes counts -/
theorem pol_hpoly {V Φ : Type} [Fintype V] [Fintype Φ] {x : V → EV 5} {l : Φ → EV 5} (P : Pol x l) (sp : Submodule.span ℝ (Set.range x) = ⊤) : PU6.HPoly x where
  span := sp
  pos := by obtain ⟨q, h⟩ := P.pos; exact ⟨vd q, h⟩
  vert i := by
    refine ⟨vd (∑ f, if l f ⬝ᵥ x i = 0 then l f else 0), ?_, fun j hj => ?_⟩
    · show (∑ f, _) ⬝ᵥ x i = 0
      rw [sum_dotProduct]; refine Finset.sum_eq_zero fun f _ => ?_
      split_ifs with q
      exacts [q, zero_dotProduct _]
    · show 0 < (∑ f, _) ⬝ᵥ x j
      rw [sum_dotProduct]
      have nn : ∀ f ∈ Finset.univ, 0 ≤ (if l f ⬝ᵥ x i = 0 then l f else 0) ⬝ᵥ x j := fun f _ => by
        split_ifs; exacts [P.nn f j, (zero_dotProduct _).ge]
      refine lt_of_le_of_ne (Finset.sum_nonneg nn) fun q => hj ?_
      have z := (Finset.sum_eq_zero_iff_of_nonneg nn).1 q.symm
      obtain ⟨c, hc⟩ := P.kv i (x j) fun f hf => by have := z f (Finset.mem_univ _); rwa [if_pos hf] at this
      exact P.iv i j c hc

theorem sysIff : SysIff := by
  classical
  intro V V' _ _ L L' g g' K K'
  let _ : Fintype (Ft L) := Fintype.ofFinite _
  let _ : Fintype (Ft L') := Fintype.ofFinite _
  constructor
  · rintro ⟨U, _, w, e, e', hw, ei, ei', dj, h1, h2, T, k, k', t1, t2⟩
    have hx : ∀ u, 0 < (fun _ : U => (1 : ℝ)) u ∧ T (hom w u) = (fun _ : U => (1 : ℝ)) u • T (hom w u) := fun u => ⟨one_pos, (one_smul ℝ _).symm⟩
    obtain ⟨φ, p1, p2⟩ := (face_x hx _).1 h1.1
    obtain ⟨ψ, r1, r2⟩ := (face_x hx _).1 h2.1
    have a : ∀ (χ : Dual ℝ (EV 5)) v, χ (T (hom w (e v))) = k v * (dv χ ⬝ᵥ g v) := fun χ v => by rw [(t1 v).2, map_smul, dv_dot]; rfl
    have b : ∀ (χ : Dual ℝ (EV 5)) v, χ (T (hom w (e' v))) = k' v * (dv χ ⬝ᵥ g' v) := fun χ v => by rw [(t2 v).2, map_smul, dv_dot]; rfl
    refine ⟨dv ψ, dv φ, fun v => ?_, fun v => ?_, fun v => ?_, fun v => ?_⟩
    · have := r2 (e v) fun ⟨v', q⟩ => dj v v' q.symm
      rw [a] at this; exact pos_of_mul_pos_right this (t1 v).1.le
    · have := p1 (e v) ⟨v, rfl⟩
      rw [a] at this; exact (mul_eq_zero.1 this).resolve_left (t1 v).1.ne'
    · have := r1 (e' v) ⟨v, rfl⟩
      rw [b] at this; exact (mul_eq_zero.1 this).resolve_left (t2 v).1.ne'
    · have := p2 (e' v) fun ⟨v', q⟩ => dj v' v q
      rw [b] at this; exact pos_of_mul_pos_right this (t2 v).1.le
  · rintro ⟨l1, l2, P⟩
    have nV : Nonempty V := by
      by_contra q; rw [not_nonempty_iff] at q
      have := K.rk; rw [Set.range_eq_empty, Submodule.span_empty, finrank_bot] at this; omega
    have nV' : Nonempty V' := by
      by_contra q; rw [not_nonempty_iff] at q
      have := K'.rk; rw [Set.range_eq_empty, Submodule.span_empty, finrank_bot] at this; omega
    obtain ⟨v0⟩ := nV
    obtain ⟨v1⟩ := nV'
    let p : EV 5 := nr l2 g' v1 - nr l1 g v0
    have p1 : l1 ⬝ᵥ p = -1 := by
      simp only [p, nr]; rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, P.b1, smul_zero, smul_eq_mul, inv_mul_cancel₀ (P.a1 v0).ne', zero_sub]
    have p2 : l2 ⬝ᵥ p = 1 := by
      simp only [p, nr]; rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, P.a2, smul_zero, smul_eq_mul, inv_mul_cancel₀ (P.b2 v1).ne', sub_zero]
    let bs := finBasisOfFinrankEq ℝ (Submodule.span ℝ (Set.range g)) K.rk
    let B : Fin 4 → EV 5 := fun i => (bs i : EV 5)
    have li : LinearIndependent ℝ B := bs.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _)
    have U2 : ∀ i, l2 ⬝ᵥ B i = 0 := fun i => by
      refine Submodule.span_induction (p := fun z _ => l2 ⬝ᵥ z = 0) ?_ (dotProduct_zero _) (fun a b _ _ h h' => by rw [dotProduct_add, h, h', add_zero]) (fun c a _ h => by rw [dotProduct_smul, h, smul_zero]) (bs i).2
      rintro _ ⟨v, rfl⟩; exact P.a2 v
    have hB := Bm_det p2 U2 li
    let h : EV 4 := fun i => l1 ⬝ᵥ B i
    have z0 : ∀ v, co p B (g v) 0 = 0 := fun v => (co_0 hB p2 U2 _).trans (P.a2 v)
    have v1' : ∀ z, l1 ⬝ᵥ z = h ⬝ᵥ Fin.tail (co p B z) - co p B z 0 := fun z => co_1 hB p1 z
    have z1 : ∀ v, co p B (g' v) 0 = h ⬝ᵥ Fin.tail (co p B (g' v)) := fun v => by
      have := v1' (g' v); rw [P.b1] at this; linarith
    have hF := univ_cls Unit
    obtain ⟨l, Q⟩ := co_fam hF (S := Unit) (p := fun _ => p) (U := fun _ => B) (fun _ => trivial) (fun _ _ => trivial) (fun _ => hB) (g := fun _ => g) (fun _ _ => trivial) (τ := fun _ => 0) (fun _ v => by rw [zero_dotProduct]; exact z0 v) fun _ => K
    obtain ⟨l', Q'⟩ := co_fam hF (S := Unit) (p := fun _ => p) (U := fun _ => B) (fun _ => trivial) (fun _ _ => trivial) (fun _ => hB) (g := fun _ => g') (fun _ _ => trivial) (τ := fun _ => h) (fun _ v => z1 v) fun _ => K'
    obtain ⟨W, Φ, _, _, x, m, Z, i, i', f0, f1, D⟩ := slab_pt (Q.pol ()) (h := h) (fun v => by have := v1' (g v); rw [z0, sub_zero] at this; exact (P.a1 v).trans_eq this) (Q'.pol ()) fun v => by rw [← z1, co_0 hB p2 U2]; exact P.b2 v
    have cx : ∀ v, x () (i v) = coE hB (g v) := fun v => by
      rw [D.x0]; show _ = co p B (g v); rw [← up_eta (co p B (g v)), z0]; rfl
    have cx' : ∀ v, x () (i' v) = coE hB (g' v) := fun v => by
      rw [D.x1]; show _ = co p B (g' v); rw [← up_eta (co p B (g' v)), z1]; rfl
    have sp : Submodule.span ℝ (Set.range (x ())) = ⊤ := by
      by_contra q
      obtain ⟨χ, χ0, le⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 q)
      have hz : ∀ f w, m () f ⬝ᵥ x () w = 0 → dv χ ⬝ᵥ x () w = 0 := fun f w _ => by rw [dv_dot]; exact le (Submodule.subset_span ⟨w, rfl⟩)
      obtain ⟨c, hc⟩ := (D.fam.pol ()).kf f0 (dv χ) fun w => hz f0 w
      obtain ⟨w, hw⟩ := (D.fam.pol ()).nz f0
      have q : dv χ ⬝ᵥ x () w = 0 := by rw [dv_dot]; exact le (Submodule.subset_span ⟨w, rfl⟩)
      rw [hc, smul_dotProduct, smul_eq_mul] at q
      have c0 := (mul_eq_zero.1 q).resolve_right hw.ne'
      exact χ0 (LinearMap.ext fun z => by rw [← dv_dot, hc, c0, zero_smul, zero_dotProduct]; rfl)
    have : Nonempty W := ⟨i v0⟩
    obtain ⟨T, w, c, hw, c0, hc⟩ := PT4.Fk.pts_of (pol_hpoly (D.fam.pol ()) sp)
    have t1 : ∀ v, 0 < c (i v) ∧ (T.trans (coE hB).symm) (hom w (i v)) = c (i v) • g v := fun v => ⟨c0 _, by rw [LinearEquiv.trans_apply, hc, map_smul, cx, LinearEquiv.symm_apply_apply]⟩
    have t2 : ∀ v, 0 < c (i' v) ∧ (T.trans (coE hB).symm) (hom w (i' v)) = c (i' v) • g' v := fun v => ⟨c0 _, by rw [LinearEquiv.trans_apply, hc, map_smul, cx', LinearEquiv.symm_apply_apply]⟩
    have dj : ∀ v v', i v ≠ i' v' := fun v v' q => D.dj v' ((D.z0 _).2 ⟨v, q.symm⟩)
    have fc : ∀ f, PU6.IsFace w {u | Z f u} := fun f => (face_x (fun u => ⟨c0 u, hc u⟩) _).2 ⟨vd (m () f), fun u hu => (D.fam.tab () f u).2 hu, fun u hu => lt_of_le_of_ne ((D.fam.pol ()).nn f u) fun q => hu ((D.fam.tab () f u).1 q.symm)⟩
    have e0 : {u | Z f0 u} = Set.range i := by ext u; exact (D.z0 u).trans ⟨fun ⟨v, q⟩ => ⟨v, q.symm⟩, fun ⟨v, q⟩ => ⟨v, q.symm⟩⟩
    have e1 : {u | Z f1 u} = Set.range i' := by ext u; exact (D.z1 u).trans ⟨fun ⟨v, q⟩ => ⟨v, q.symm⟩, fun ⟨v, q⟩ => ⟨v, q.symm⟩⟩
    refine ⟨W, inferInstance, w, i, i', hw, D.i0, D.i1, dj, jf_facet K t1 (e0 ▸ fc f0) ?_, jf_facet K' t2 (e1 ▸ fc f1) ?_, _, _, _, t1, t2⟩
    · intro q; obtain ⟨v, hv⟩ := Set.eq_univ_iff_forall.1 q (i' v1); exact dj _ _ hv
    · intro q; obtain ⟨v, hv⟩ := Set.eq_univ_iff_forall.1 q (i v0); exact dj _ _ hv.symm

theorem IsSys.symm {V V' : Type} {g : V → EV 5} {g' : V' → EV 5} (h : IsSys g g') : IsSys g' g := by
  obtain ⟨U, i, w, e, e', hw, ei, ei', dj, h1, h2, T, k, k', t1, t2⟩ := h
  exact ⟨U, i, w, e', e, hw, ei', ei, fun v v' q => dj v' v q.symm, h2, h1, T, k', k, t2, t1⟩

/-- the hypothesis `Fac3` loses nothing: a marked facet has it, with its own face list -/
theorem sys_fac {V V' : Type} [Fintype V] {g : V → EV 5} {g' : V' → EV 5} (h : IsSys g g') : Fac3 {Z | Fc g Z} g := by
  obtain ⟨U, _, w, e, e', hw, ei, -, -, h1, -, T, k, k', t1, -⟩ := h
  have hx : ∀ u, 0 < (fun _ : U => (1 : ℝ)) u ∧ T (hom w u) = (fun _ : U => (1 : ℝ)) u • T (hom w u) := fun u => ⟨one_pos, (one_smul ℝ _).symm⟩
  have H := hpoly_x hw hx
  have a : ∀ (χ : Dual ℝ (EV 5)) v, χ (T (hom w (e v))) = k v * χ (g v) := fun χ v => by rw [(t1 v).2, map_smul]; rfl
  have E := (ext_x hx _).1 h1
  obtain ⟨φ, p1, p2⟩ := E.1
  have pz : ∀ u, φ (T (hom w u)) = 0 ↔ u ∈ Set.range e := fun u => by rw [p2]; rfl
  have φg : ∀ v, φ (g v) = 0 := fun v => by
    have := (pz (e v)).2 ⟨v, rfl⟩
    rw [a] at this; exact (mul_eq_zero.1 this).resolve_left (t1 v).1.ne'
  have ann : (Submodule.span ℝ (Set.range g)).dualAnnihilator = Submodule.span ℝ {φ} := by
    refine le_antisymm (fun D hD => ?_) ?_
    · obtain ⟨c, hc⟩ := Ext.extreme H p1 (p2 ▸ E) D fun u hu => by
        obtain ⟨v, rfl⟩ := (pz u).1 hu
        rw [a, (Submodule.mem_dualAnnihilator D).1 hD _ (Submodule.subset_span ⟨v, rfl⟩), mul_zero]
      exact Submodule.mem_span_singleton.2 ⟨c, hc.symm⟩
    · rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_dualAnnihilator]
      intro z hz
      refine Submodule.span_induction (p := fun z _ => φ z = 0) ?_ (map_zero _) (fun a b _ _ h h' => by rw [map_add, h, h', add_zero]) (fun c a _ h => by rw [map_smul, h, smul_zero]) hz
      rintro _ ⟨v, rfl⟩; exact φg v
  have φ0 : φ ≠ 0 := fun q => by
    obtain ⟨u, hu⟩ := (Set.ne_univ_iff_exists_notMem _).1 h1.2.1
    exact hu ((pz u).1 (by rw [q]; rfl))
  have r := Subspace.finrank_add_finrank_dualAnnihilator_eq (Submodule.span ℝ (Set.range g))
  rw [ann, finrank_span_singleton φ0, finrank_fin_fun] at r
  refine ⟨by omega, ?_, fun i => ?_, fun Z => Iff.rfl⟩
  · obtain ⟨χ, h⟩ := H.pos
    refine ⟨dv χ, fun v hv => absurd hv (Set.notMem_empty v), fun v _ => ?_⟩
    have := h (e v); rw [a] at this; rw [dv_dot]; exact pos_of_mul_pos_right this (t1 v).1.le
  · obtain ⟨χ, h, h'⟩ := H.vert (e i)
    refine ⟨dv χ, ?_, fun v hv => ?_⟩
    · rintro v rfl; rw [a] at h; rw [dv_dot]; exact (mul_eq_zero.1 h).resolve_left (t1 v).1.ne'
    · have := h' (e v) fun q => hv (ei q)
      rw [a] at this; rw [dv_dot]; exact pos_of_mul_pos_right this (t1 v).1.le

end PT4.Jl
