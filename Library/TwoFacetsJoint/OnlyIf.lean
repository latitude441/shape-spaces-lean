/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoFacetsJoint.Rigid
public import Library.TwoFacetsJoint.WhichPairs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Theorem 1 for two marked facets from its core `FacetNull`.
A realization is a family Q of 4-polytopes with one face lattice, regular over a model θ : S' -> S. `FacetNull` over S' gives the null-homotopy for the family of the facets of Q. At each y the facets of Q_(θ y) have the joint class of (g, g') at θ y. So `nfr_congr` carries the condition to the family g o θ, g' o θ over S'. The inverse of θ is continuous and its graph is semialgebraic, so composition with θ^-1 gives the condition over S.

Notes on the statements. `FacetNull` is a hypothesis here, stated; no other hypothesis, no cited theorem.

=== STATEMENTS
* facetOnly_of, facetIffS_of, facetIffC_of : Theorem 1 for two marked facets from its core `FacetNull`.
* fc_map : a face is carried by a linear map
* symm_cd : The inverse of a regular homeomorphism is continuous and definable
-/

/-! # Two facets joint: only if

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Jf

open PT4.Jc

open PT4.Dm PT4.Fp PT4.Jl unitInterval

open PT4Fin (Eh hom)

/-- a face is carried by a linear map -/
theorem fc_map {V : Type} {g h : V → EV 5} (T : EV 5 →ₗ[ℝ] EV 5) {k : V → ℝ} (k0 : ∀ v, 0 < k v) (e : ∀ v, T (h v) = k v • g v) {Z : Set V} (H : Fc g Z) : Fc h Z := by
  obtain ⟨q, q1, q2⟩ := H
  have val : ∀ v, (q ᵥ* LinearMap.toMatrix' T) ⬝ᵥ h v = k v * (q ⬝ᵥ g v) := fun v => by
    rw [← dotProduct_mulVec, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix', e, dotProduct_smul, smul_eq_mul]
  exact ⟨_, fun v hv => by rw [val, q1 v hv, mul_zero], fun v hv => by rw [val]; exact mul_pos (k0 v) (q2 v hv)⟩

theorem fc_equiv {V : Type} {g h : V → EV 5} (T : EV 5 ≃ₗ[ℝ] EV 5) {k : V → ℝ} (k0 : ∀ v, 0 < k v) (e : ∀ v, T (h v) = k v • g v) (Z : Set V) : Fc h Z ↔ Fc g Z :=
  ⟨fc_map T.symm.toLinearMap (k := fun v => (k v)⁻¹) (fun v => inv_pos.2 (k0 v)) fun v => by
    show T.symm (g v) = _
    rw [T.symm_apply_eq, map_smul, e, smul_smul, inv_mul_cancel₀ (k0 v).ne', one_smul], fc_map T.toLinearMap k0 e⟩

/-- R^5 and the homogeneous coordinates -/
def Jh : EV 5 ≃ₗ[ℝ] Eh 4 where
  toFun z := (z 0, fun i => z i.succ)
  invFun z := Fin.cons z.1 z.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv z := by funext i; refine Fin.cases rfl (fun _ => rfl) i
  right_inv z := rfl

theorem Jh_ve (p : Fin 4 → ℝ) : Jh (ve p) = ((1, p) : ℝ × (Fin 4 → ℝ)) := by
  refine Prod.ext rfl (funext fun i => ?_)
  fin_cases i <;> rfl

variable {s s' : Type} {E H : Finset (MvPolynomial s ℚ)} {E' H' : Finset (MvPolynomial s' ℚ)}

/-- the inverse of a regular homeomorphism is continuous and definable -/
theorem symm_cd [Finite s] [Finite s'] (θ : Basic E' H' ≃ₜ Basic E H) (hθ : IsModel E H E' H' θ) (i : s') : (fun y => (θ.symm y).1 i) ∈ CD (Basic E H) := by
  refine ⟨(continuous_apply i).comp (continuous_subtype_val.comp θ.symm.continuous), grf_df (dn_to ?_)⟩
  choose t t1 t2 using fun j => expl_df (.reg (hθ j))
  have D : Dn fun z : (s ⊕ Unit) ⊕ s' → ℝ => (fun a => z (.inr a)) ∈ Basic E' H' ∧ (∀ j, t j (fun a => z (.inr a)) = z (.inl (.inl j))) ∧ z (.inl (.inr ())) = z (.inr i) :=
    ((basic_dn E' H').sub Sum.inr).and ((Dn.fin fun j => Dn.eq ((t1 j).sub' Sum.inr) (DF.crd _)).and (Dn.eq (DF.crd _) (DF.crd _)))
  refine D.ex.congr fun z => ⟨?_, ?_⟩
  · rintro ⟨y, rfl⟩
    refine ⟨(θ.symm y).1, (θ.symm y).2, fun j => ?_, rfl⟩
    show t j (θ.symm y).1 = y.1 j
    rw [t2, θ.apply_symm_apply]
  · rintro ⟨x, hx, h1, h2⟩
    refine ⟨θ ⟨x, hx⟩, funext fun a => ?_⟩
    rcases a with a | a
    · exact (h1 a).symm.trans (t2 a ⟨x, hx⟩)
    · show z (.inr ()) = (θ.symm (θ ⟨x, hx⟩)).1 i
      rw [θ.symm_apply_apply]; exact h2

theorem cd_pullD {k k' : Type} [Finite k] [Finite k'] {S : Set (k → ℝ)} {S' : Set (k' → ℝ)} {φ : S → S'} (hφ : ∀ i, (fun y => (φ y).1 i) ∈ CD S) {f : S' → ℝ} (h : f ∈ CD S') : (fun y => f (φ y)) ∈ CD S := by
  obtain ⟨c, a, a1, a2⟩ := h
  choose c1 t t1 t2 using hφ
  refine ⟨c.comp (Continuous.subtype_mk (continuous_pi c1) _), _, a1.comp t1, fun y => ?_⟩
  exact (congrArg a (funext fun i => t2 i y)).trans (a2 _)

theorem cdt_pullD {k k' : Type} [Finite k] [Finite k'] {S : Set (k → ℝ)} {S' : Set (k' → ℝ)} {φ : S → S'} (hφ : ∀ i, (fun y => (φ y).1 i) ∈ CD S) {f : I × S' → ℝ} (h : f ∈ CDT S') : (fun x : I × S => f (x.1, φ x.2)) ∈ CDT S := by
  obtain ⟨c, a, a1, a2⟩ := h
  choose c1 t t1 t2 using hφ
  have cφ : Continuous φ := Continuous.subtype_mk (continuous_pi c1) _
  refine ⟨c.comp (continuous_fst.prodMk (cφ.comp continuous_snd)), _, a1.comp (f := Sum.elim (fun i z => t i fun j => z (.inl j)) fun _ z => z (.inr ())) (by rintro (i | i); exacts [(t1 i).sub' Sum.inl, DF.crd _]), fun x => ?_⟩
  refine Eq.trans (congrArg a (funext fun i => ?_)) (a2 (x.1, φ x.2))
  rcases i with i | i; exacts [t2 i x.2, rfl]

variable {V V' : Type} {L : Set (Set V)} {L' : Set (Set V')}

theorem nfr_pullD {k k' : Type} [Finite k] [Finite k'] {S : Set (k → ℝ)} {S' : Set (k' → ℝ)} {φ : S → S'} (hφ : ∀ i, (fun y => (φ y).1 i) ∈ CD S) {g : S' → V → EV 5} {g' : S' → V' → EV 5} (N : NFr (CD S') (CDT S') L L' g g') : NFr (CD S) (CDT S) L L' (fun y => g (φ y)) fun y => g' (φ y) := by
  obtain ⟨l1, l2, a, b, c, d, A, B, a', b', c', d', A', B', M, h1, h2, h3, h4, h5, h6, K, Ho, k1, k2, k3, k4⟩ := N
  exact ⟨fun y => l1 (φ y), fun y => l2 (φ y), a, b, c, d, A, B, a', b', c', d', A', B', fun y => M (φ y), fun i => cd_pullD hφ (h1 i), fun i => cd_pullD hφ (h2 i), fun y => h3 _, h4, h5, fun y => h6 _,
    K, fun x => Ho (x.1, φ x.2), fun i j => cdt_pullD hφ (k1 i j), fun x => k2 _, fun y => k3 _, fun y => k4 _⟩

theorem facetOnly_of (HN : FacetNull) [Fintype s] (hne : (Basic E H).Nonempty) [Fintype V] [Fintype V'] {g : Basic E H → V → EV 5} {g' : Basic E H → V' → EV 5} (gr : ∀ v a, Reg E H fun y => g y v a) (gr' : ∀ v a, Reg E H fun y => g' y v a)
    (K : ∀ y, Fac3 L (g y)) (K' : ∀ y, Fac3 L' (g' y)) (R : RealizedF E H L L' g g') : NullFrG L L' g g' := by
  obtain ⟨U, fU, Q, e, e', s1, f1, E1, H1, θ, mo, q1, q2, q3, i1, i2, i3, q4, q5, q6, q7⟩ := R
  have : Nonempty (Basic E1 H1) := ⟨θ.symm ⟨_, hne.some_mem⟩⟩
  have jo : ∀ y, JointF (g y) (g' y) (Q y) e e' := fun y => by
    obtain ⟨Θ, -, t1, t2⟩ := q7 y
    let w : PT4.G.Real (Q y) := ⟨Q y, q2 y, q3 y y⟩
    have := t2 w
    rwa [(t1 w y).2 (PT4.G.proj_refl _)] at this
  have jT : ∀ y, ∃ (T : EV 5 ≃ₗ[ℝ] EV 5) (k : V → ℝ) (k' : V' → ℝ), (∀ v, 0 < k v ∧ T (ve (Q y (e v))) = k v • g y v) ∧ ∀ v, 0 < k' v ∧ T (ve (Q y (e' v))) = k' v • g' y v := fun y => by
    obtain ⟨T, k, k', a, b⟩ := jo y
    exact ⟨Jh.trans T, k, k', fun v => ⟨(a v).1, by rw [LinearEquiv.trans_apply, Jh_ve]; exact (a v).2⟩, fun v => ⟨(b v).1, by rw [LinearEquiv.trans_apply, Jh_ve]; exact (b v).2⟩⟩
  have sy : ∀ y, IsSys (fun v => ve (Q y (e v))) fun v => ve (Q y (e' v)) := fun y =>
    ⟨U, fU, Q y, e, e', q2 y, i1, i2, i3, (q4 y).1, (q4 y).2, Jh.symm, fun _ => 1, fun _ => 1, fun v => ⟨one_pos, by rw [one_smul, LinearEquiv.symm_apply_eq, Jh_ve]⟩, fun v => ⟨one_pos, by rw [one_smul, LinearEquiv.symm_apply_eq, Jh_ve]⟩⟩
  have F1 : ∀ y Z, Fc (fun v => ve (Q y (e v))) Z ↔ Z ∈ L := fun y Z => by
    obtain ⟨T, k, k', a, -⟩ := jT y
    exact (fc_equiv T (fun v => (a v).1) (fun v => (a v).2) Z).trans ((K y).ls Z)
  have F2 : ∀ y Z, Fc (fun v => ve (Q y (e' v))) Z ↔ Z ∈ L' := fun y Z => by
    obtain ⟨T, k, k', -, a⟩ := jT y
    exact (fc_equiv T (fun v => (a v).1) (fun v => (a v).2) Z).trans ((K' y).ls Z)
  have N1 := HN s1 E1 H1 ⟨_, (Classical.arbitrary (Basic E1 H1)).2⟩ U (fun y => Q (θ y)) q1 (fun y => q2 _) (fun y y' => q3 _ _) V V' L L' e e' i1 i2 i3 (fun y => q4 _) (fun y => F1 _) fun y => F2 _
  unfold NullFrG at N1 ⊢
  rw [csF_eq (basic_dn _ _), csG_eq (basic_dn _ _)] at N1 ⊢
  have cr : ∀ {f : Basic E H → ℝ}, Reg E H f → (fun y => f (θ y)) ∈ CD (Basic E1 H1) := fun h => expl_cd (.reg (Reg.pullM mo h))
  have Kh : ∀ y, Fac3 L fun v => ve (Q y (e v)) := fun y => ⟨(sys_fac (sy y)).rk, (sys_fac (sy y)).pt, (sys_fac (sy y)).vt, F1 y⟩
  have Kh' : ∀ y, Fac3 L' fun v => ve (Q y (e' v)) := fun y => ⟨(sys_fac (sy y).symm).rk, (sys_fac (sy y).symm).pt, (sys_fac (sy y).symm).vt, F2 y⟩
  have N2 := nfr_congr (g := fun y => g (θ y)) (g' := fun y => g' (θ y)) (fun v a => cr (gr v a)) (fun v a => cr (gr' v a)) (fun y => Kh (θ y)) (fun y => Kh' (θ y)) (fun y => K _) (fun y => K' _)
    (fun y => (sysIff V V' L L' _ _ (K _) (K' _)).1 ⟨U, fU, Q (θ y), e, e', q2 _, i1, i2, i3, (q4 _).1, (q4 _).2, jo _⟩) (fun y => by obtain ⟨T, k, k', a, b⟩ := jT (θ y); exact ⟨T.toLinearMap, k, k', a, b⟩) N1
  have N3 := nfr_pullD (φ := fun y => θ.symm y) (symm_cd θ mo) N2
  simpa only [θ.apply_symm_apply] using N3

/-- THEOREM 1 for every S, from the core of the half "only if" -/
theorem facetIffS_of (HN : FacetNull) : FacetIffS := fun s _ E H hne V V' _ _ L L' g g' gr gr' K K' _ =>
  ⟨facetOnly_of HN hne gr gr' K K', facetIfS s E H hne V V' L L' g g' gr gr' K K'⟩

/-- THEOREM 1 for compact S, a continuous null-homotopy, from the core of the half "only if" -/
theorem facetIffC_of (HN : FacetNull) : FacetIffC := fun s _ E H hne hc V V' _ _ L L' g g' gr gr' K K' _ =>
  ⟨fun R => nullFrG_N (facetOnly_of HN hne gr gr' K K' R), facetIfC s E H hne hc V V' L L' g g' gr gr' K K'⟩

end PT4.Jf
