/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.SymmetryExactAnyDim.RigidHosts
public import Library.SymmetryExactAnyDim.Assembly

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The polytopes W(y) with no other automorphism, from the host lemma with the rigid clause.
Let beta be an automorphism. The list w y o beta is a realization, so it is projectively equivalent, names kept, to some w y'. This gives a linear bijection Phi that carries the vector V of P_y' to a positive multiple of the vector beta V of P_y. Both are configurations of |G| copies T a x0(a^(-1) y) and of the vertices of the other hosts [(ext): each vertex is a face; (hid): the table of the glueing]. By the rigid clause, for the copy a = 1 there is g with y' = g^(-1) y and Phi = c T g. So Phi(V of P_y') is on the ray of T g (V of P_y') = pm g V of P_y. So beta V = pm g V.

Notes on the statements. The theorem has a hypothesis on hosts, `FamHostG b`. The theorem `famHostW` in `EveryDimension.lean` proves it for b = True, in each dimension that is at least 5. No cited theorem.

=== STATEMENTS
* asmG : The polytopes W(y) with no other automorphism, from the host lemma with the rigid clause.
-/

/-! # Symmetry exact any dim: rigid assembly

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Syd

open PT4.Dm PT4.Dm.Ct PT4.Fp PT4.Fdm PT4Fin

open PT4.Du (Eqv Cht)

open PT4.Fa (Reg.one Reg.zero Reg.dot qr)

section

variable {D : ℕ} {N G Q ν st : Type} [Group G] [MulAction G N] [Fintype N] [Fintype G] [Fintype Q] [Fintype ν] [Fintype st] {X : SCmb D N (G × Q)} (cc : ∀ g v i, X.c (sh g v) i = g • X.c v i)
  {H : N → EV (D + 2)} {u : G × Q → EV (D + 2)} (R : SRl X H (Pi.single 0 1) u) {T : G → EV (D + 2) ≃ₗ[ℝ] EV (D + 2)} (hH : ∀ g n y, H (g • n) ⬝ᵥ T g y = H n ⬝ᵥ y) (hs : ∀ g y, T g y 0 = y 0)
  (hT : ∀ g g' z, T (g * g') z = T g (T g' z))
  {E0 H0 : Finset (MvPolynomial st ℚ)} (ne : (Basic E0 H0).Nonempty) [MulAction G (Basic E0 H0)] (ar : ∀ (g : G) i, Reg E0 H0 fun y => (g • y).1 i)
  {ze : Basic E0 H0 → ν → ℝ} (zr : ∀ j, Reg E0 H0 fun y => ze y j) (zb : ∀ y j, |ze y j| ≤ 1) (zi : Function.Injective ze)
  (zc : ∀ (Z : Type) [TopologicalSpace Z] (f : Z → Basic E0 H0), (∀ j, Continuous fun z => ze (f z) j) → Continuous f)
  (nf : ∀ g v i, sh g v = X.fl v i → ∀ y : Basic E0 H0, g • y ≠ y)
  (Hr : ∀ n a, Reg E0 H0 fun _ => H n a) (ur : ∀ v a, Reg E0 H0 fun _ => u v a) (Tr : ∀ g i a, Reg E0 H0 fun _ => T g (Pi.single i 1) a)

variable {b₀ : Prop}

include cc R hH hs hT ne ar zr zb zi zc nf Hr ur Tr in
set_option maxHeartbeats 1000000 in
/-- THE POLYTOPES OF THEOREM A over a basic set of states with regular action -/
theorem asmG [Nontrivial Q] (hD : 2 ≤ D) (DH : FamHostG b₀ (D + 2)) (N0 : ℕ) : ∃ (V : Type) (_ : Fintype V) (w : Basic E0 H0 → V → Fin (D + 1) → ℝ) (pm : G →* Equiv.Perm V),
    N0 < Fintype.card V ∧ Function.Injective pm ∧ (∀ y, PU6.IsPolytope (w y)) ∧ (∀ y y', PU6.IsCombIso (w y) (w y') (Equiv.refl V)) ∧
    (∀ y (W : V → Fin (D + 1) → ℝ), PU6.IsCombIso (w y) W (Equiv.refl V) → ∃! y', PU6.IsProjIso (w y') W (Equiv.refl V)) ∧ (∀ V' k, Reg E0 H0 fun y => w y V' k) ∧
    (∀ g y V', T g (Fin.cons 1 (w y V')) = Fin.cons 1 (w (g • y) (pm g V'))) ∧
    (∀ (Z' : Type) [TopologicalSpace Z'] (W : Z' → V → Fin (D + 1) → ℝ) (f : Z' → Basic E0 H0), (∀ a k, Continuous fun z => W z a k) → (∀ z, PU6.IsProjIso (w (f z)) (W z) (Equiv.refl V)) → Continuous f) ∧
    (b₀ → ∀ y (β : Equiv.Perm V), PU6.IsCombIso (w y) (w y) β → ∃ g, β = pm g) ∧
    ∀ y0, ∃ Θ : PT4.G.Cls (w y0) ≃ₜ Basic E0 H0, ∀ (r : PT4.G.Real (w y0)) (y : Basic E0 H0), Θ (PT4.G.cl r) = y ↔ PU6.IsProjIso (w y) r.1 (Equiv.refl V) := by
  classical
  have hs' : ∀ g y, (Pi.single 0 1 : EV (D + 2)) ⬝ᵥ T g y = (Pi.single 0 1 : EV (D + 2)) ⬝ᵥ y := fun g y => by rw [s0_dot, s0_dot, hs]
  obtain ⟨δ, ep, ka, τ, SM, hTb, tr, base⟩ := hostsBG R ne ar zr zb Hr (reg_single 0) ur hD DH
  obtain ⟨U, S, fU, fS, x, t, Z, hN, HH, LK, xe, xr, rig⟩ := hostsCG cc R hH hs' hT ar Tr (N0 + 1) (Classical.arbitrary Q) base
  have nU : ∀ q, Nonempty (U q) := fun q => Fintype.card_pos_iff.1 (by have := hN q; omega)
  have : Nonempty (Basic E0 H0) := ne.to_subtype
  have fE : Fintype X.Eg := Fintype.ofFinite _
  have GG := geoS cc R hH hs' zb zi nf SM hTb tr xe (by omega)
  have p := glueS HH GG
  have x0' : ∀ j V, 0 < XS x j V 0 := fun j V => by
    rw [← s0_dot (XS x j V)]
    refine R.pos (fun n => (p j).nn (.inl (.inl n)) V) ?_
    obtain ⟨m, hm⟩ := (p j).pos
    intro e; have := hm V; rw [e, dotProduct_zero] at this; exact lt_irrefl _ this
  let w : Basic E0 H0 → (Σ v : G × Q, U v.2) → Fin (D + 1) → ℝ := fun j V k => XS x j V k.succ / XS x j V 0
  have hw : ∀ j V, chE (D + 1) (hom (w j) V) = (XS x j V 0)⁻¹ • XS x j V := fun j V => by
    ext i
    refine Fin.cases ?_ (fun k => ?_) i
    · show (1 : ℝ) = (XS x j V 0)⁻¹ * XS x j V 0; rw [inv_mul_cancel₀ (x0' j V).ne']
    · show XS x j V k.succ / XS x j V 0 = (XS x j V 0)⁻¹ * XS x j V k.succ; rw [div_eq_inv_mul]
  obtain ⟨c1, c2, c3⟩ := glue_endS HH GG LK (chE (D + 1)) w (fun j V => (XS x j V 0)⁻¹) fun j V => ⟨inv_pos.2 (x0' j V), hw j V⟩
  have wr : ∀ V' k, Reg E0 H0 fun y => w y V' k := fun V k => by
    obtain ⟨κ, k0, hk⟩ := xr V.1 V.2
    have : (fun y => w y V k) = fun y => (κ y * x V.1 y V.2 k.succ) / (κ y * x V.1 y V.2 0) := funext fun y => (mul_div_mul_left _ _ (k0 y).ne').symm
    rw [this]
    exact (hk _).div (hk _) fun y => (mul_pos (k0 y) (x0' y V)).ne'
  let pm : G →* Equiv.Perm (Σ v : G × Q, U v.2) := MonoidHom.toHomPerm
    { toFun := fun g V => ⟨sh g V.1, V.2⟩
      map_one' := by funext V; obtain ⟨⟨a, q⟩, w⟩ := V; show (⟨(1 * a, q), w⟩ : Σ v : G × Q, U v.2) = _; rw [one_mul]; rfl
      map_mul' := fun g g' => by funext V; obtain ⟨⟨a, q⟩, w⟩ := V; show (⟨(g * g' * a, q), w⟩ : Σ v : G × Q, U v.2) = ⟨(g * (g' * a), q), w⟩; rw [mul_assoc] }
  have pmv : ∀ g V, pm g V = ⟨sh g V.1, V.2⟩ := fun g V => rfl
  let q0 : Q := Classical.arbitrary Q
  refine ⟨_, inferInstance, w, pm, ?_, fun g g' h => ?_, c1, c2, c3, wr, fun g y V => ?_, and_of ?_ fun sc => ⟨fun hb y β hβ => ?_, ?_⟩⟩
  · have h1 : Fintype.card (U q0) ≤ Fintype.card (Σ v : G × Q, U v.2) := Fintype.card_le_of_injective (fun w : U q0 => (⟨((1 : G), q0), w⟩ : Σ v : G × Q, U v.2)) fun a b h => by simpa using h
    have := hN q0; omega
  · have h1 := congrArg (fun e : Equiv.Perm (Σ v : G × Q, U v.2) => (e ⟨((1 : G), q0), Classical.arbitrary _⟩).1.1) h
    simp only [pmv, sh, mul_one] at h1; exact h1
  · have e1 : ∀ y V, (Fin.cons 1 (w y V) : EV (D + 2)) = (XS x y V 0)⁻¹ • XS x y V := hw
    have e2 : XS x (g • y) (pm g V) = T g (XS x y V) := xe g V.1 y V.2
    rw [e1, e1, map_smul, e2, hs]
  · intro Z' _ W f Wc hW
    obtain ⟨v, i, hv⟩ := free_ex X
    have br : ∀ z, Eqv (XS x (f z)) (fun V => chE (D + 1) (hom (W z) V)) := fun z =>
      (Cht.proj (⟨chE (D + 1), fun V => (XS x (f z) V 0)⁻¹, fun V => ⟨inv_pos.2 (x0' (f z) V), hw (f z) V⟩⟩ : Cht (XS x (f z)) (w (f z)))
        (show Cht (fun V => chE (D + 1) (hom (W z) V)) (W z ∘ Equiv.refl _) from ⟨chE (D + 1), fun _ => 1, fun V => ⟨one_pos, (one_smul ℝ _).symm⟩⟩)).1 (hW z)
    choose gg kk hg using br
    -- the slopes at the free edge
    let R' : Fin 3 ⊕ (ν ⊕ ν) → Fin 3 ⊕ Mu ν
      | .inl k => ![.inl 0, .inr (.inl (none, 0)), .inr (.inl (none, 1))] k
      | .inr (.inl j) => .inr (.inl (some j, 1))
      | .inr (.inr j) => .inr (.inr (none, some j))
    let q : Basic E0 H0 → ν ⊕ ν → ℝ := fun y m => 2 * slp X ze y v i (R' (.inr m))
    have q1 : ∀ y j, q y (.inl j) + q y (.inr j) = 2 * ze (v.1⁻¹ • y) j := fun y j => by
      show 2 * ((ze (v.1⁻¹ • y) j - ze ((X.fl v i).1⁻¹ • y) j) / 2) + 2 * (sg v.2 (X.fl v i).2 * ((ze (v.1⁻¹ • y) j + ze ((X.fl v i).1⁻¹ • y) j) / 2)) = _
      rw [hv]; ring
    have qe : ∀ y r, ka * slp X ze y v i (R' r) = ka / 2 * qr (q y) r := fun y r => by
      rcases r with k | m
      · fin_cases k
        · show ka * 0 = ka / 2 * 0; ring
        · show ka * (sg v.2 (X.fl v i).2 / 2) = ka / 2 * 1; rw [hv]; ring
        · show ka * (sg v.2 (X.fl v i).2) = ka / 2 * 2; rw [hv]; ring
      · show _ = ka / 2 * (2 * slp X ze y v i (R' (.inr m))); ring
    have qi : Function.Injective q := fun y y' h => smul_left_cancel v.1⁻¹ (zi (funext fun j => by have := q1 y j; rw [h, q1 y'] at this; linarith))
    have key := fun m => state_Q qi (PT4.Topo.alg_cont Z') p (fun j j' F V => (HS_tab HH GG j F V).trans (HS_tab HH GG j' F V).symm) (W := fun z V => chE (D + 1) (hom (W z) V)) (fun V a => ?_) (st := f) (g := gg) (k := kk) hg
      (fun k => .inl (.inl (X.c v (i.succAbove k)))) (fun r => .inl (.inr (X.eg v i, R' r))) (α := fun r => τ i (R' r)) (e := ep) (c := ka / 2) (S := Pi.single 0 1) (t := tau X H u v i) SM.e0 (half_pos SM.k0)
      (fun y r => by
        show FS X H _ u τ ep ka _ (.inr (X.eg v i, R' r)) = _
        rw [FS_eg (slp_odd y)]; unfold cut PT4.Fdm.EcR; rw [qe]; rfl)
      (fun y z => edge_ker R v i) m
    · have h1 : Continuous fun z => v.1⁻¹ • f z := zc Z' _ fun j => by
        have h2 : (fun z => ze (v.1⁻¹ • f z) j) = fun z => (q (f z) (.inl j) + q (f z) (.inr j)) / 2 := funext fun z => by rw [q1]; ring
        rw [h2]; exact (Continuous.add (key (.inl j)) (key (.inr j))).div_const 2
      have h3 : Continuous fun y : Basic E0 H0 => v.1 • y := continuous_induced_rng.2 (continuous_pi fun m => PT4.Fp.Reg.cont (ar v.1 m))
      have h4 : f = fun z => v.1 • v.1⁻¹ • f z := funext fun z => (smul_inv_smul _ _).symm
      rw [h4]; exact h3.comp h1
    · show Continuous fun z => (Fin.cons 1 (W z V) : EV (D + 2)) a
      refine Fin.cases ?_ (fun k => ?_) a
      · simp only [Fin.cons_zero]; exact continuous_const
      · simp only [Fin.cons_succ]; exact Wc V k
  · -- no other automorphism
    obtain ⟨x0, f0, n, rc, hn, hx, hf⟩ := rig hb
    let W' : Type := {V : Σ v : G × Q, U v.2 // V.1.2 ≠ q0}
    let e : (G × U q0) ⊕ W' ≃ Σ v : G × Q, U v.2 := Equiv.ofBijective (Sum.elim (fun p => ⟨(p.1, q0), p.2⟩) Subtype.val) (by
      constructor
      · rintro (⟨a, w1⟩ | ⟨V, hV⟩) (⟨a', w2⟩ | ⟨V', hV'⟩) h
        · have h' : (⟨(a, q0), w1⟩ : Σ v : G × Q, U v.2) = ⟨(a', q0), w2⟩ := h
          obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h'
          obtain rfl : a = a' := congrArg Prod.fst h1
          rw [eq_of_heq h2]
        · have h' : (⟨(a, q0), w1⟩ : Σ v : G × Q, U v.2) = V' := h
          exact absurd (by rw [← h']) hV'
        · have h' : V = (⟨(a', q0), w2⟩ : Σ v : G × Q, U v.2) := h
          exact absurd (by rw [h']) hV
        · exact congrArg Sum.inr (Subtype.ext h)
      · rintro ⟨⟨a, q⟩, w1⟩
        by_cases h : q = q0
        · subst h; exact ⟨.inl (a, w1), rfl⟩
        · exact ⟨.inr ⟨⟨(a, q), w1⟩, h⟩, rfl⟩)
    let M : G → EV (D + 2) ≃ₗ[ℝ] EV (D + 2) := T
    let z : Basic E0 H0 → W' → EV (D + 2) := fun y V => XS x y V.1
    have ce : ∀ y v, cv x0 (fun a : G => a⁻¹ • y) M (z y) v = XS x y (e v) := fun y v => by
      rcases v with ⟨a, w1⟩ | V
      · exact (hx a y w1).symm
      · rfl
    have CF : ∀ y, Cf x0 f0 (fun a : G => a⁻¹ • y) M (z y) := fun y => by
      refine ⟨fun v => ?_, fun a σ v hv => ?_⟩
      · obtain ⟨φ, h1, h2⟩ := (PT4.G.face_iff _ _).1 (PT4Fin.face_vertex _ (c1 y).2 (e v))
        have h3 : ∀ V, dv ((φ.comp (chE (D + 1)).symm.toLinearMap)) ⬝ᵥ XS x y V = XS x y V 0 * φ (1, w y V) := fun V => by
          have h4 : XS x y V = XS x y V 0 • chE (D + 1) (hom (w y) V) := by rw [hw, smul_smul, mul_inv_cancel₀ (x0' y V).ne', one_smul]
          rw [dv_dot]
          show φ ((chE (D + 1)).symm (XS x y V)) = _
          conv_lhs => rw [h4]
          rw [map_smul, LinearEquiv.symm_apply_apply, map_smul]; rfl
        refine ⟨dv ((φ.comp (chE (D + 1)).symm.toLinearMap)), ?_, fun v' hv' => ?_⟩
        · rw [ce, h3]
          have h5 : e v ∈ {i | φ (1, w y i) = 0} := by rw [← h2]; rfl
          rw [show φ (1, w y (e v)) = 0 from h5, mul_zero]
        · rw [ce, h3]
          refine mul_pos (x0' y _) (lt_of_le_of_ne (h1 _) fun h => hv' (e.injective ?_))
          have h5 : e v' ∈ ({e v} : Set _) := by rw [h2]; exact h.symm
          exact h5
      · obtain ⟨c, c0, hc⟩ := hf a y σ
        have h1 : 0 < t (a, q0) y σ ⬝ᵥ XS x y (e v) := by
          refine lt_of_le_of_ne (HS_nn HH GG y (.inr ⟨(a, q0), σ⟩) (e v)) fun h => ?_
          obtain ⟨w1, h2, -⟩ := (HS_tab HH GG y (.inr ⟨(a, q0), σ⟩) (e v)).1 h.symm
          exact hv w1 (e.injective h2)
        rw [hc] at h1
        rw [ce]; exact pos_of_mul_pos_right h1 c0.le
    have hβ' : PU6.IsCombIso (w y) (fun V => w y (β V)) (Equiv.refl _) := (comb_re _ _ _).1 hβ
    obtain ⟨y', hy', -⟩ := c3 y _ hβ'
    obtain ⟨Φ, l, hl⟩ := (Cht.proj (⟨chE (D + 1), fun V => (XS x y' V 0)⁻¹, fun V => ⟨inv_pos.2 (x0' y' V), hw y' V⟩⟩ : Cht (XS x y') (w y'))
      (⟨chE (D + 1), fun V => (XS x y (β V) 0)⁻¹, fun V => ⟨inv_pos.2 (x0' y (β V)), hw y (β V)⟩⟩ : Cht (fun V => XS x y (β V)) (fun V => w y (β V)))).1 hy'
    have lin : ∀ V, Φ (XS x y' V) = (l V)⁻¹ • XS x y (β V) := fun V => by
      have h : XS x y (β V) = l V • Φ (XS x y' V) := (hl V).2
      rw [h, smul_smul, inv_mul_cancel₀ (hl V).1.ne', one_smul]
    obtain ⟨a', h1, c, c0, hc⟩ := rc G W' le_rfl (by
        have h1 : Function.Injective fun V : W' => (⟨V.1.1, Fin.cast (hn _ V.2) (Fintype.equivFin _ V.1.2)⟩ : Σ v : G × Q, Fin (n v.2)) := by
          rintro ⟨⟨v, u1⟩, hv⟩ ⟨⟨v', u2⟩, hv'⟩ h
          obtain ⟨h2, h3⟩ := Sigma.mk.inj_iff.1 h
          obtain rfl : v = v' := h2
          have h4 := (Fintype.equivFin (U v.2)).injective (Fin.cast_injective _ (eq_of_heq h3))
          have h5 : u1 = u2 := h4
          subst h5; rfl
        have := Fintype.card_le_of_injective _ h1
        simpa [Fintype.card_sigma] using this) (fun a => a⁻¹ • y') (fun a => a⁻¹ • y) M M (z y') (z y) (CF y') (CF y) Φ ((e.trans β).trans e.symm) (fun v => (l (e v))⁻¹)
      (fun v => ⟨inv_pos.2 (hl _).1, by rw [ce, ce, lin]; simp⟩) 1
    have h2 : y' = a'⁻¹ • y := by have h3 : (1 : G)⁻¹ • y' = a'⁻¹ • y := h1; rwa [inv_one, one_smul] at h3
    refine ⟨a', Equiv.ext fun V => ?_⟩
    have T1 : ∀ e, T 1 e = e := fun e => (T 1).injective (by rw [← hT, one_mul])
    have h3 : (l V)⁻¹ • XS x y (β V) = c • XS x y (pm a' V) := by
      have h4 : XS x (a' • y') (pm a' V) = T a' (XS x y' V) := xe a' V.1 y' V.2
      rw [h2, smul_inv_smul] at h4
      rw [← lin, h4]
      have h5 := hc (XS x y' V)
      rw [show M 1 = T 1 from rfl, T1, h2] at h5
      rw [← h2] at h5 ⊢; exact h5
    refine (p y).iv (pm a' V) (β V) (l V * c) ?_
    rw [mul_smul, ← h3, smul_smul, mul_inv_cancel₀ (hl V).1.ne', one_smul]
  -- the homeomorphism
  have Qi : ∀ y y', PU6.IsProjIso (w y) (w y') (Equiv.refl _) ↔ y = y' := fun y y' => ⟨fun h => (c3 y' (w y') (c2 y' y')).unique h (PT4.G.proj_refl _), by rintro rfl; exact PT4.G.proj_refl _⟩
  have Qe : ∀ (y) (κ : Type) [Fintype κ] (W : κ → Fin (D + 1) → ℝ) (σ : (Σ v : G × Q, U v.2) ≃ κ), PU6.IsCombIso (w y) W σ → ∃! y', PU6.IsProjIso (w y') W σ := fun y κ _ W σ hW =>
    c3 y (fun V => W (σ V)) fun S => by rw [(comb_re _ _ _).1 hW S]
  exact homeo_end c1 c2 Qi Qe (fun V a => PT4.Fp.Reg.cont (wr V a)) sc

end

end PT4.Syd
