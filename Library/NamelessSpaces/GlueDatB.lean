/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.NamelessSpaces.GlueData

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: the notation of Section 3.2 for a carrier, with names. Written from the Lean proof.

names_ex. By (G1) the group acts freely on V_0. Choose a set Q of representatives of the orbits; then each v in V_0 is g q for exactly one pair (g, q).
gc_car. The image of a facet under g is a facet, by the equivariance of the family, so G acts on the table of facets and vertices. By (G2) two edges at one vertex in one orbit are equal. By (G3) an element that keeps an edge keeps each facet that contains it.
top_car. The vertex vectors (1, X_a) and the forms H_F give a double description for each y with one table. They are regular in y by the formula for H_F. (P1) says that each v in V_0 is on d facets, (P2) that the graph is connected, and (P3) that each other vertex is determined by its facets that contain a member of V_0.
edg_iff. A pair of names is an edge exactly if only these two names are on all facets that contain both of them.

=== STATEMENTS
* names_ex : For a carrier there are a finite set Q and a bijection from G x Q to V_0 that takes the left products to the action of G.
* gc_car : The group of a carrier acts on the table of the facets and vertices as the star lemma needs it: edges at one vertex in one orbit are equal, and an element that keeps an edge keeps each facet that contains it.
* top_car : The vertex vectors and the forms H_F of a carrier are an open family of polytopes over S as the star lemma needs it.
* edg_iff : Two members of V_0 are joined in the graph of the table if and only if they are joined by an edge of the graph of the carrier.
-/

/-! # Nameless spaces: glue dat b

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PL.N2.Gl

open PT4.Dm (EV Pol)

open PT4.Jc (Edg TopFam)

open PT4.Fp (Reg)

open PT4.Gf (av)

open PT4.Syd (sh)

open PL.N2.St (GC)

open PU6 (IsPolytope IsFace IsCombIso)

open PT4Fin (hom Eh IsFacet)

open PT4.Mf (chM hm)

open scoped Classical

section

variable {m n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V] {S : Set (Fin n → ℝ)} [MulAction G S]

variable {X : S → V → Fin (m + 1) → ℝ} {V0 : Set V} {ρ : G →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ}

/-- the vertices outside `V₀` -/
abbrev Au (V0 : Set V) : Type := {a : V // a ∉ V0}

/-- the action on the vertices outside `V₀` -/
@[reducible] def actA (C : Carrier ρ X V0) : MulAction G (Au V0) where
  smul g a := ⟨g • a.1, fun h => a.2 (by have := C.inv0 g⁻¹ _ h; rwa [inv_smul_smul] at this)⟩
  one_smul a := Subtype.ext (one_smul G a.1)
  mul_smul g h a := Subtype.ext (mul_smul g h a.1)

/-- the names of the facets -/
abbrev Fa (X : S → V → Fin (m + 1) → ℝ) : Type := {Z : Set V // Fc X Z}

/-- the action on the facets -/
@[reducible] def actF (C : Carrier ρ X V0) : MulAction G (Fa X) where
  smul g Z := ⟨(g • ·) '' Z.1, fc_smul C g Z.2⟩
  one_smul Z := Subtype.ext (by show ((1 : G) • ·) '' Z.1 = Z.1; simp)
  mul_smul g h Z := Subtype.ext (by show ((g * h) • ·) '' Z.1 = (g • ·) '' ((h • ·) '' Z.1); rw [Set.image_image]; simp only [mul_smul])

/-- `V₀ = G × Q` -/
theorem names_ex (C : Carrier ρ X V0) : ∃ (Q : Type) (_ : Fintype Q) (φ : G × Q → V), Function.Injective φ ∧ (∀ v, v ∈ V0 ↔ ∃ p, φ p = v) ∧ ∀ g p, φ (sh g p) = g • φ p := by
  let act : MulAction G V0 := { smul := fun g a => ⟨g • a.1, C.inv0 g _ a.2⟩, one_smul := fun a => Subtype.ext (one_smul G a.1), mul_smul := fun g h a => Subtype.ext (mul_smul g h a.1) }
  let mk : V0 → Quotient (MulAction.orbitRel G V0) := Quotient.mk _
  have sv : ∀ (g : G) (a : V0), (g • a).1 = g • a.1 := fun _ _ => rfl
  have mo : ∀ q : Quotient (MulAction.orbitRel G V0), mk q.out = q := fun q => Quotient.out_eq q
  refine ⟨Quotient (MulAction.orbitRel G V0), Fintype.ofFinite _, fun p => (p.1 • p.2.out).1, ?_, fun v => ⟨fun hv => ?_, ?_⟩, fun g p => ?_⟩
  · rintro ⟨g, q⟩ ⟨g', q'⟩ h
    have h : g • q.out = g' • q'.out := Subtype.ext h
    have e : q = q' := by
      rw [← mo q, ← mo q']
      exact Quotient.sound (MulAction.orbitRel_apply.2 ⟨g⁻¹ * g', by show (g⁻¹ * g') • q'.out = q.out; rw [mul_smul, ← h, inv_smul_smul]⟩)
    subst e
    have := C.G1 q.out.1 q.out.2 (g'⁻¹ * g) (by rw [← sv, mul_smul, h, inv_smul_smul])
    exact Prod.ext (inv_mul_eq_one.1 this).symm rfl
  · obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1 (Quotient.exact (mo (mk ⟨v, hv⟩)).symm : (MulAction.orbitRel G V0) ⟨v, hv⟩ (mk ⟨v, hv⟩).out)
    exact ⟨(g, mk ⟨v, hv⟩), congrArg Subtype.val hg⟩
  · rintro ⟨p, rfl⟩; exact (p.1 • p.2.out).2
  · show ((g * p.1) • p.2.out).1 = g • (p.1 • p.2.out).1
    rw [← sv, mul_smul]

variable {Q : Type} [Fintype Q] {φ : G × Q → V}

/-- the vertex with a name -/
def em (V0 : Set V) (φ : G × Q → V) : Au V0 ⊕ (G × Q) → V := Sum.elim Subtype.val φ

theorem em_bij (φi : Function.Injective φ) (φr : ∀ v, v ∈ V0 ↔ ∃ p, φ p = v) : Function.Bijective (em V0 φ) := by
  refine ⟨?_, fun v => ?_⟩
  · rintro (a | p) (b | q) h
    · exact congrArg _ (Subtype.ext h)
    · exact absurd ((φr _).2 ⟨q, h.symm⟩) a.2
    · exact absurd ((φr _).2 ⟨p, h⟩) b.2
    · exact congrArg _ (φi h)
  · by_cases h : v ∈ V0
    · obtain ⟨p, hp⟩ := (φr v).1 h; exact ⟨.inr p, hp⟩
    · exact ⟨.inl ⟨v, h⟩, rfl⟩

theorem em_av (C : Carrier ρ X V0) (φg : ∀ g p, φ (sh g p) = g • φ p) (g : G) (u : Au V0 ⊕ (G × Q)) : em V0 φ (@av _ _ _ _ (actA C) g u) = g • em V0 φ u := by
  rcases u with a | p; exacts [rfl, φg g p]

/-- the table: which facet contains which vertex -/
def Zt (X : S → V → Fin (m + 1) → ℝ) (V0 : Set V) (φ : G × Q → V) (F : Fa X) (u : Au V0 ⊕ (G × Q)) : Prop := em V0 φ u ∈ F.1

theorem edg_iff (C : Carrier ρ X V0) (φi : Function.Injective φ) (φr : ∀ v, v ∈ V0 ↔ ∃ p, φ p = v) (y0 : S) (p q : G × Q) : Edg (Zt X V0 φ) p q ↔ Eg X V0 (φ p) (φ q) := by
  have key : ∀ y, IsFace (X y) {φ p, φ q} ↔ ∀ u, (∀ f : Fa X, Zt X V0 φ f (.inr p) → Zt X V0 φ f (.inr q) → Zt X V0 φ f u) → u = .inr p ∨ u = .inr q := fun y => by
    rw [edge_tab (C.poly y)]
    constructor
    · intro h u hu
      exact (h (em V0 φ u) fun Z h1 h2 h3 => hu ⟨Z, fac_const C h1⟩ h2 h3).imp (fun e => (em_bij φi φr).1 (a₂ := .inr p) e) fun e => (em_bij φi φr).1 (a₂ := .inr q) e
    · intro h v hv
      obtain ⟨u, rfl⟩ := (em_bij φi φr).2 v
      exact (h u fun f h1 h2 => hv f.1 (f.2 y) h1 h2).imp (fun e => by rw [e]; rfl) fun e => by rw [e]; rfl
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨(φr _).2 ⟨p, rfl⟩, (φr _).2 ⟨q, rfl⟩, fun e => h1 (φi e), fun y => (key y).2 h2⟩
  · rintro ⟨-, -, h1, h2⟩; exact ⟨fun e => h1 (congrArg φ e), (key y0).1 (h2 y0)⟩

/-- the group acts on the table -/
theorem gc_car (C : Carrier ρ X V0) (φi : Function.Injective φ) (φr : ∀ v, v ∈ V0 ↔ ∃ p, φ p = v) (φg : ∀ g p, φ (sh g p) = g • φ p) (y0 : S) :
    @GC G Q (Au V0) (Fa X) _ (actA C) (actF C) (Zt X V0 φ) := by
  let _ := actA C
  let _ := actF C
  have sg : ∀ (g : G) v w, s(φ (sh g v), φ (sh g w)) = s(g • φ v, g • φ w) := fun g v w => by rw [φg, φg]
  have mp : ∀ {v w v' w' : G × Q}, s(v, w) = s(v', w') → s(φ v, φ w) = s(φ v', φ w') := fun h => by have := congrArg (Sym2.map φ) h; simpa using this
  refine ⟨fun g f u => ?_, fun g v w w' h1 h2 h => ?_, fun g v w h1 h f h2 h3 => ?_⟩
  · show em V0 φ (av g u) ∈ (g • ·) '' f.1 ↔ em V0 φ u ∈ f.1
    rw [em_av C φg]; exact (MulAction.injective g).mem_set_image
  · by_contra k
    refine C.G2 _ _ _ ((edg_iff C φi φr y0 _ _).1 h1) ((edg_iff C φi φr y0 _ _).1 h2) (fun e => k (φi e)) g ?_
    rw [← sg]; exact mp h
  · by_cases g1 : g = 1
    · rw [g1, one_smul]
    · exact Subtype.ext ((C.G3 g g1 _ _ ((edg_iff C φi φr y0 _ _).1 h1) (by rw [← sg]; exact mp h)).2 f.1 f.2 h2 h3)

end

section

variable {m n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V] {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G (Basic E0 H0)]

variable {X : Basic E0 H0 → V → Fin (m + 1) → ℝ} {V0 : Set V} {ρ : G →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ} {Q : Type} [Fintype Q] {φ : G × Q → V}

/-- the vertex vectors with names -/
def xt (X : Basic E0 H0 → V → Fin (m + 1) → ℝ) (V0 : Set V) (φ : G × Q → V) (y : Basic E0 H0) (u : Au V0 ⊕ (G × Q)) : EV (m + 2) := hm (X y) (em V0 φ u)

/-- the facet forms `H_F` with names -/
noncomputable def ht (X : Basic E0 H0 → V → Fin (m + 1) → ℝ) (y : Basic E0 H0) (F : Fa X) : EV (m + 2) := ve (HF (X y) F.1)

theorem ht_x (y : Basic E0 H0) (F : Fa X) (a : V) : ht X y F ⬝ᵥ hm (X y) a = HF (X y) F.1 (hom (X y) a) := ve_dot (HF (X y) F.1) (hom (X y) a)

theorem ht_tab (C : Carrier ρ X V0) (y : Basic E0 H0) (F : Fa X) (a : V) : ht X y F ⬝ᵥ hm (X y) a = 0 ↔ a ∈ F.1 := by
  rw [ht_x]
  refine ⟨fun h => ?_, (HF_form (C.poly y) (F.2 y)).1 a⟩
  by_contra k; exact ((HF_form (C.poly y) (F.2 y)).2 a k).ne' h

theorem top_car (C : Carrier ρ X V0) (φi : Function.Injective φ) (φr : ∀ v, v ∈ V0 ↔ ∃ p, φ p = v) (y0 : Basic E0 H0) :
    TopFam E0 H0 (xt X V0 φ) (ht X) (Zt X V0 φ) where
  pol y := by
    let b : Fa X ≃ {Z : Set V // IsFacet (X y) Z} := ⟨fun Z => ⟨Z.1, Z.2 y⟩, fun Z => ⟨Z.1, fac_const C Z.2⟩, fun _ => rfl, fun _ => rfl⟩
    exact PT4.Dma.pol_rn (pol_HF (C.poly y)) (Equiv.ofBijective _ (em_bij φi φr)) b
  tab y F u := ht_tab C y F _
  xr u a := by
    refine Fin.cases ?_ (fun k => ?_) a
    · exact r1
    · exact C.reg _ k
  lr F a := ve_reg (φ := fun y => HF (X y) F.1) (fun z hz => HF_reg C.reg F.1 (z := fun _ => (chM (m + 1)).symm z) (by obtain ⟨q, hq⟩ := hz 0; show Reg E0 H0 fun _ => z 0; rw [hq]; exact Reg.const q)
    fun k => by obtain ⟨q, hq⟩ := hz k.succ; show Reg E0 H0 fun _ => z k.succ; rw [hq]; exact Reg.const q) a
  P1 p := by
    rw [← C.P1 (φ p) ((φr _).2 ⟨p, rfl⟩) y0]
    exact Nat.card_congr ⟨fun f => ⟨f.1.1, f.1.2 y0, f.2⟩, fun f => ⟨⟨f.1, fac_const C f.2.1⟩, f.2.2⟩, fun _ => rfl, fun _ => rfl⟩
  P2 := by
    have e := fun p q => edg_iff C φi φr y0 (p := p) (q := q)
    refine ⟨fun p q => ?_, ?_⟩
    · have := C.P2 (φ p) ((φr _).2 ⟨p, rfl⟩) (φ q) ((φr _).2 ⟨q, rfl⟩)
      have key : ∀ v, Relation.ReflTransGen (Eg X V0) (φ p) v → ∃ q, φ q = v ∧ Relation.ReflTransGen (Edg (Zt X V0 φ)) p q := fun v h => by
        induction h with
        | refl => exact ⟨p, rfl, .refl⟩
        | tail _ h ih =>
          obtain ⟨q, rfl, hq⟩ := ih
          obtain ⟨q', rfl⟩ := (φr _).1 h.2.1
          exact ⟨q', rfl, hq.tail ((e _ _).2 h)⟩
      obtain ⟨q', h1, h2⟩ := key _ this
      rwa [φi h1] at h2
    · obtain ⟨v, w, h, -⟩ := C.G4
      obtain ⟨p, rfl⟩ := (φr _).1 h.1
      obtain ⟨q, rfl⟩ := (φr _).1 h.2.1
      exact ⟨p, q, (e _ _).2 h⟩
  P3 y a z hz := by
    let W := Submodule.span ℝ {ψ | ∃ Z, IsFacet (X y) Z ∧ a.1 ∈ Z ∧ (∃ v ∈ V0, v ∈ Z) ∧ ψ = HF (X y) Z}
    have h1 := Subspace.finrank_add_finrank_dualCoannihilator_eq W
    rw [show finrank ℝ W = m + 1 from C.P3 a.1 a.2 y, PT4Fin.finrank_Eh] at h1
    have mem : ∀ z : Eh (m + 1), (∀ Z, IsFacet (X y) Z → a.1 ∈ Z → (∃ v ∈ V0, v ∈ Z) → HF (X y) Z z = 0) → z ∈ W.dualCoannihilator := fun z hz => by
      rw [Submodule.mem_dualCoannihilator]
      intro ψ hψ
      induction hψ using Submodule.span_induction with
      | mem ψ h => obtain ⟨Z, a1, a2, a3, rfl⟩ := h; exact hz Z a1 a2 a3
      | zero => rfl
      | add ψ χ _ _ h1 h2 => rw [LinearMap.add_apply, h1, h2, add_zero]
      | smul c ψ _ h1 => rw [LinearMap.smul_apply, h1, smul_zero]
    obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one (show finrank ℝ W.dualCoannihilator = 1 by omega) (x := ⟨hom (X y) a.1, mem _ fun Z b1 b2 _ => (HF_form (C.poly y) b1).1 _ b2⟩)
      (fun k => one_ne_zero (congrArg (fun p : W.dualCoannihilator => p.1.1) k)) ⟨(chM (m + 1)).symm z, mem _ fun Z b1 b2 ⟨v, b3, b4⟩ => by
        obtain ⟨p, rfl⟩ := (φr _).1 b3
        rw [← ve_dot']; exact hz ⟨Z, fac_const C b1⟩ b2 ⟨p, b4⟩⟩
    refine ⟨c, ?_⟩
    have := congrArg (fun p : W.dualCoannihilator => chM (m + 1) p.1) hc
    simp only [LinearEquiv.apply_symm_apply] at this
    rw [← this]; exact map_smul (chM (m + 1)) c (hom (X y) a.1)

end

end PL.N2.Gl
