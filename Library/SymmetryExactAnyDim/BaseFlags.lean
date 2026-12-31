/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.SymmetryExactAnyDim.Frame
public import Library.FacetEveryDimension.PrismFlag
public import Library.FacetEveryDimension.Prism

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The complete flags of a polytope with a group, named by G x Q.
Diamond property: exactly one other flag differs in the place i. The flag graph is connected. Orbits: choose one flag q in each orbit; (a,q) -> a q is a bijection, since the action is free. One orbit only would give |flags| <= |G|.

Notes on the statements. Every set of vectors with these ranks; the freeness and the number of flags are hypotheses here. No cited theorem.

=== STATEMENTS
* flag_scmb, orb_split, flags_G : The complete flags of a polytope with a group, named by G x Q.
-/

/-! # Symmetry exact any dim: base flags

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix

set_option linter.unusedSectionVars false

namespace PT4.Syd

open PT4.Dm PT4.Dm.Prm PT4.GConv PT4.Mk

/-- other names for the corners -/
def SCmb.tr {D : ℕ} {N C C' : Type} (X : SCmb D N C) (φ : C' ≃ C) : SCmb D N C' where
  c v := X.c (φ v)
  fl v i := φ.symm (X.fl (φ v) i)
  lab := X.lab
  lc v := X.lc (φ v)
  inj v w h := φ.injective (X.inj _ _ h)
  f1 v i j h := by rw [φ.apply_symm_apply]; exact X.f1 _ i j h
  f2 v i := by rw [φ.apply_symm_apply]; exact X.f2 _ i
  f3 v w i h := by
    rcases X.f3 (φ v) (φ w) i h with e | e
    · exact .inl (φ.injective e)
    · exact .inr (by rw [← e, φ.symm_apply_apply])
  con v w := by
    have : ∀ b, Relation.ReflTransGen (fun v w => ∃ i, w = X.fl v i) (φ v) b → Relation.ReflTransGen (fun v w => ∃ i, w = φ.symm (X.fl (φ v) i)) v (φ.symm b) := fun b h => by
      induction h with
      | refl => rw [φ.symm_apply_apply]
      | tail _ e ih => obtain ⟨i, rfl⟩ := e; exact ih.tail ⟨i, by rw [φ.apply_symm_apply]⟩
    have := this _ (X.con (φ v) (φ w)); rwa [φ.symm_apply_apply] at this
  cov n := by obtain ⟨v, i, h⟩ := X.cov n; exact ⟨φ.symm v, i, by rw [φ.apply_symm_apply]; exact h⟩

section

variable {V E : Type} [Finite V] [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {x : V → E} {D : ℕ}

theorem flag_scmb (hr : rk x Set.univ = D + 1 + 1) (h0 : Vf x ∅) (h1 : ∀ i, Vf x {i}) (hD : 1 ≤ D) : ∃ X : SCmb D (Fcs x (D + 1)) (Flg x (D + 1)), ∀ f i, (X.c f i).1 = f.1 (i.1 + 1) := by
  classical
  choose fl f1 f2 using fun (g : Flg x (D + 1)) (a : Fin (D + 1)) => flip h0 g a.1 a.2
  let c : Flg x (D + 1) → Fin (D + 1) → Fcs x (D + 1) := fun g i => fc (by omega) g i.1
  have cv : ∀ g i, (c g i).1 = g.1 (i.1 + 1) := fun g i => fc_val _ g i.2
  have mkD : ∀ {Z} (c : Ch x (D + 1 + 1) Z), ∀ i, i ≤ D + 1 → (⟨_, mk_flag hr c⟩ : Flg x (D + 1)).1 i = Z i := fun c i hi => ext_le hi
  have st1 : ∀ {Z Z'} (c : Ch x (D + 1 + 1) Z) (c' : Ch x (D + 1 + 1) Z'), (∃ k, ∀ i, i ≤ D + 1 + 1 → i ≠ k → Z i = Z' i) →
      Relation.ReflTransGen (fun v w => ∃ i, w = fl v i) (⟨_, mk_flag hr c⟩ : Flg x (D + 1)) ⟨_, mk_flag hr c'⟩ := fun {Z Z'} c c' ⟨k, hk⟩ => by
    set g : Flg x (D + 1) := ⟨_, mk_flag hr c⟩ with hg
    set g' : Flg x (D + 1) := ⟨_, mk_flag hr c'⟩ with hg'
    by_cases q : g = g'
    · rw [q]
    · obtain ⟨a, a1, a2⟩ : ∃ a, a < D + 1 ∧ g.1 (a + 1) ≠ g'.1 (a + 1) := by
        by_contra k; push Not at k; exact q (Flg.eq h0 k)
      have ak : a + 1 = k := by
        by_contra k'; exact a2 (by rw [mkD c _ (by omega), mkD c' _ (by omega)]; exact hk _ (by omega) k')
      have d : Df g g' a := ⟨fun i hi => by
        rcases Nat.lt_or_ge i (D + 1) with q | q
        · rw [mkD c _ (by omega), mkD c' _ (by omega)]; exact hk _ (by omega) (by omega)
        · rw [g.2.2 _ (by omega), g'.2.2 _ (by omega)], a2⟩
      exact .single ⟨⟨a, a1⟩, f2 g ⟨a, a1⟩ _ d⟩
  have path : ∀ {Z Z'}, Relation.ReflTransGen (Rs x (D + 1 + 1) Set.univ) Z Z' → ∀ (c : Ch x (D + 1 + 1) Z) (c' : Ch x (D + 1 + 1) Z'),
      Relation.ReflTransGen (fun v w => ∃ i, w = fl v i) (⟨_, mk_flag hr c⟩ : Flg x (D + 1)) ⟨_, mk_flag hr c'⟩ := fun {Z Z'} p => by
    induction p with
    | refl => exact fun _ _ => .refl
    | tail _ h ih => exact fun c c' => (ih c h.1).trans (st1 h.1 c' h.2.2.2.2)
  have self : ∀ g : Flg x (D + 1), (⟨_, mk_flag hr g.2.1⟩ : Flg x (D + 1)) = g := fun g => Flg.eq h0 fun i hi => mkD g.2.1 _ (by omega)
  refine ⟨{ c := c
            fl := fl
            lab := fun τ => ⟨rk x τ.1 - 1, by have := τ.2.2; omega⟩
            lc := fun v i => Fin.ext (by show rk x (c v i).1 - 1 = i.1; rw [cv, (v.2.1.1 (i.1 + 1) (by omega)).2]; omega)
            inj := fun v w h => Flg.eq h0 fun i hi => by have := congrArg Subtype.val (h ⟨i, hi⟩); rwa [cv, cv] at this
            f1 := fun v i j h => Subtype.ext (by rw [cv, cv]; exact ((f1 v i).1 _ fun e => h (Fin.ext e)).symm)
            f2 := fun v i h => (f1 v i).2 (by have := congrArg Subtype.val h; rw [cv, cv] at this; exact this.symm)
            f3 := fun v w i h => by
              have e : ∀ j, j ≠ i.1 → v.1 (j + 1) = w.1 (j + 1) := fun j hj => by
                rcases Nat.lt_or_ge j (D + 1) with q | q
                · have := congrArg Subtype.val (h ⟨j, q⟩ fun e => hj (congrArg Fin.val e)); rw [cv, cv] at this; exact this.symm
                · rw [v.2.2 _ (by omega), w.2.2 _ (by omega)]
              by_cases q : v.1 (i.1 + 1) = w.1 (i.1 + 1)
              · refine .inl (Flg.eq h0 fun j _ => ?_)
                by_cases k : j = i.1
                · rw [k]; exact q.symm
                · exact (e j k).symm
              · exact .inr (f2 v i w ⟨e, q⟩)
            con := fun v w => ?_
            cov := fun n => ?_ }, cv⟩
  · have := path (conn_ch h0 (D + 1 + 1) Set.univ v.1 w.1 v.2.1 w.2.1 (v.2.2 _ (by omega)) (w.2.2 _ (by omega))) v.2.1 w.2.1
    rwa [self, self] at this
  · obtain ⟨L, Lf, Ln, C, c1, -, -⟩ := flag_comb hr h0 h1 (by omega)
    obtain ⟨g, m, h⟩ := C.cov (.inl n)
    rw [c1] at h
    split_ifs at h with q
    exact ⟨g, ⟨m.1, q⟩, Sum.inl_injective h⟩

end

/-! ## Orbits -/
theorem orb_split {G C : Type} [Group G] [Fintype G] [Fintype C] [MulAction G C] (free : ∀ (g : G) (c : C), g • c = c → g = 1) (big : Fintype.card G < Fintype.card C) :
    ∃ (Q : Type) (_ : Fintype Q) (_ : Nontrivial Q) (φ : G × Q ≃ C), ∀ g v, φ (sh g v) = g • φ v := by
  classical
  let Q : Type := Quotient (MulAction.orbitRel G C)
  have : Fintype Q := Fintype.ofFinite _
  let f : G × Q → C := fun v => v.1 • v.2.out
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨a, q⟩ ⟨b, r⟩ h
      have h' : a • q.out = b • r.out := h
      have e : q = r := by
        rw [← Quotient.out_eq q, ← Quotient.out_eq r]
        refine Quotient.sound (s := MulAction.orbitRel G C) (MulAction.orbitRel_apply.2 ⟨a⁻¹ * b, ?_⟩)
        show (a⁻¹ * b) • r.out = q.out; rw [mul_smul, ← h', inv_smul_smul]
      subst e
      have := free (b⁻¹ * a) q.out (by rw [mul_smul, h', inv_smul_smul])
      rw [inv_mul_eq_one] at this; rw [this]
    · intro c
      have h : (MulAction.orbitRel G C) (Quotient.out (⟦c⟧ : Q)) c := Quotient.exact (Quotient.out_eq (⟦c⟧ : Q))
      obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1 h
      exact ⟨(g⁻¹, ⟦c⟧), by show g⁻¹ • Quotient.out (⟦c⟧ : Q) = c; rw [← hg]; exact inv_smul_smul g c⟩
  refine ⟨Q, inferInstance, ?_, Equiv.ofBijective f hf, fun g v => mul_smul _ _ _⟩
  by_contra hn
  rw [not_nontrivial_iff_subsingleton] at hn
  have h1 : Fintype.card C = Fintype.card (G × Q) := (Fintype.card_of_bijective hf).symm
  have h2 := Fintype.card_le_one_iff_subsingleton.2 hn
  rw [Fintype.card_prod] at h1
  have := Nat.mul_le_mul_left (Fintype.card G) h2; omega

section

variable {V E G : Type} [Finite V] [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {x : V → E} {D : ℕ} [Group G] (pm : G →* Equiv.Perm V) (L : G → E ≃ₗ[ℝ] E) (hL : ∀ g a, L g (x a) = x (pm g a))

include L hL

theorem vf_im (g : G) {Z : Set V} (h : Vf x Z) : Vf x (pm g '' Z) := by
  obtain ⟨f, f1, f2⟩ := h
  have e : ∀ a, f ((L g).symm (x (pm g a))) = f (x a) := fun a => by rw [← hL, LinearEquiv.symm_apply_apply]
  refine ⟨f ∘ₗ (L g).symm.toLinearMap, ?_, fun i hi => ?_⟩
  · rintro _ ⟨a, ha, rfl⟩; exact (e a).trans (f1 a ha)
  · obtain ⟨a, rfl⟩ := (pm g).surjective i
    exact (f2 a fun h => hi (Set.mem_image_of_mem _ h)).trans_eq (e a).symm

omit [Finite V] in
theorem rk_im (g : G) (Z : Set V) : rk x (pm g '' Z) = rk x Z := by
  unfold rk
  have : x '' (pm g '' Z) = (L g).toLinearMap '' (x '' Z) := by
    rw [Set.image_image, Set.image_image]; exact Set.image_congr fun a _ => (hL g a).symm
  rw [this, Submodule.span_image]
  exact LinearEquiv.finrank_map_eq (L g) _

/-- the group on the faces -/
def fcAct (n : ℕ) : MulAction G (Fcs x n) where
  smul g τ := ⟨pm g '' τ.1, vf_im pm L hL g τ.2.1, by rw [rk_im pm L hL]; exact τ.2.2⟩
  one_smul τ := Subtype.ext (by show pm 1 '' τ.1 = τ.1; rw [map_one]; exact Set.image_id _)
  mul_smul g h τ := Subtype.ext (by show pm (g * h) '' τ.1 = pm g '' (pm h '' τ.1); rw [map_mul, Set.image_image]; rfl)

/-- the group on the flags -/
def flAct (n : ℕ) : MulAction G (Flg x n) where
  smul g f := ⟨fun i => pm g '' f.1 i, ⟨fun i hi => ⟨vf_im pm L hL g (f.2.1.1 i hi).1, by rw [rk_im pm L hL]; exact (f.2.1.1 i hi).2⟩, fun i j h1 h2 => Set.image_mono (f.2.1.2 i j h1 h2)⟩,
    fun i hi => by show pm g '' f.1 i = _; rw [f.2.2 i hi, Set.image_univ]; exact (pm g).range_eq_univ⟩
  one_smul τ := Subtype.ext (funext fun i => by show pm 1 '' τ.1 i = τ.1 i; rw [map_one]; exact Set.image_id _)
  mul_smul g h τ := Subtype.ext (funext fun i => by show pm (g * h) '' τ.1 i = pm g '' (pm h '' τ.1 i); rw [map_mul, Set.image_image]; rfl)

/-- THE FLAGS AS G x Q -/
theorem flags_G [Fintype G] (hr : rk x Set.univ = D + 1 + 1) (h0 : Vf x ∅) (h1 : ∀ i, Vf x {i}) (hD : 1 ≤ D) (free : ∀ g (f : Flg x (D + 1)), (∀ i, pm g '' f.1 i = f.1 i) → g = 1) (big : Fintype.card G < Nat.card (Flg x (D + 1))) :
    ∃ (_ : MulAction G (Fcs x (D + 1))) (Q : Type) (_ : Fintype Q) (_ : Nontrivial Q) (φ : G × Q ≃ Flg x (D + 1)) (X : SCmb D (Fcs x (D + 1)) (G × Q)),
      (∀ g (τ : Fcs x (D + 1)), (g • τ).1 = pm g '' τ.1) ∧ (∀ v i, (X.c v i).1 = (φ v).1 (i.1 + 1)) ∧ (∀ g v i, X.c (sh g v) i = g • X.c v i) ∧ ∀ g v i, (φ (sh g v)).1 i = pm g '' (φ v).1 i := by
  classical
  let _ := fcAct pm L hL (x := x) (D + 1)
  let _ := flAct pm L hL (x := x) (D + 1)
  have : Fintype (Flg x (D + 1)) := Fintype.ofFinite _
  obtain ⟨Q, fQ, nQ, φ, hφ⟩ := orb_split (G := G) (C := Flg x (D + 1)) (fun g f h => free g f fun i => congrArg (fun f : Flg x (D + 1) => f.1 i) h) (by rwa [Nat.card_eq_fintype_card] at big)
  obtain ⟨X, hX⟩ := flag_scmb hr h0 h1 hD
  have hφ' : ∀ g v i, (φ (sh g v)).1 i = pm g '' (φ v).1 i := fun g v i => by rw [hφ]; rfl
  refine ⟨_, Q, fQ, nQ, φ, X.tr φ, fun g τ => rfl, fun v i => hX _ i, fun g v i => Subtype.ext ?_, hφ'⟩
  show (X.c (φ (sh g v)) i).1 = pm g '' (X.c (φ v) i).1
  rw [hX, hX, hφ']

end

end PT4.Syd
