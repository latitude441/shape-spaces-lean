/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetFamilyDim.Open
public import Library.FacetEveryDimension.Onewin
public import Library.FacetEveryDimension.Apart

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Near each thin star all stars have one window lattice (`oneWin`).

Notes on the statements. For every r. No cited theorem.

=== STATEMENTS
* oneWin : Here d = r + 4 and the vectors are in R^(r+5), for any r >= 0. Near each star with the strict conditions there are an open set of thin stars and rational further vectors such that all stars near one of the thin stars have one window lattice: the statement `OneWin` for the regular window (`oneWin`).
* ph_nn : The pieces of a form on the list
* near_one : One lattice near P1 = P1' + c(P1') h0
-/

/-! # Facet family dim: onewin

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology

namespace PT4.Fdm.W

open PT4.Dm PT4.Dm.W

open PT4.Dim (F5 FF Ix one)

section

variable {r nb : ℕ} {I V J : Type} [Fintype I] [Fintype V] [Fintype J] {θ : FF r ≃ₗ[ℝ] EV (r + 5)} {h0 : EV (r + 5)} {d : Pd r J} {q : J → V ⊕ I} {A : Dat r J nb} {W Δ B : ℕ} {inc : V → I → Prop}

/-- the pieces of a form on the list -/
theorem ph_nn {g : V ⊕ I → EV (r + 5)} {n : EV (r + 5)} (hn : ∀ v, 0 ≤ n ⬝ᵥ lA (htE θ d) q (coE (I := I) (V := V) θ d A) g v) (i) : 0 ≤ pf θ n (wl d q A (fun c => θ.symm (g c)) i) := by
  obtain ⟨x, rfl⟩ := em_sur A i
  have := hn x; rw [lA_eq] at this; exact this

theorem list_span (P : Par d A W Δ B) {g : V ⊕ I → EV (r + 5)} (h : OG θ d q Δ g) (D : EV (r + 5)) (hD : ∀ u, D ⬝ᵥ lA (htE θ d) q (coE (I := I) (V := V) θ d A) g u = 0) : D = 0 := by
  by_contra k
  have a := one_pos P (D := dg d q fun c => θ.symm (g c)) h.h (pf_ne (θ := θ) k) (ph_nn (d := d) (q := q) (A := A) fun u => (hD u).ge)
  have b := one_pos P (D := dg d q fun c => θ.symm (g c)) h.h (pf_ne (θ := θ) (neg_ne_zero.2 k)) (ph_nn (d := d) (q := q) (A := A) fun u => by rw [neg_dotProduct, hD u, neg_zero])
  have e : pf θ (-D) (one, 0) = -pf θ D (one, 0) := by show (-D) ⬝ᵥ _ = -(D ⬝ᵥ _); rw [neg_dotProduct]
  rw [e] at b
  linarith

/-- one lattice near P1 = P1' + c(P1') h0 -/
theorem near_one (Pn : Pins d q) (Pa : Par d A W Δ B) (h00 : InnP W (-pf θ h0)) (Ic : Inc inc) {w : (I → EV (r + 5)) → V → EV (r + 5)} {c : (I → EV (r + 5)) → I → ℝ}
    (wmod : ∀ (P : I → EV (r + 5)) (δ : I → ℝ), w (fun e => P e + δ e • h0) = w P) (wc : Continuous w) {P1' G : I → EV (r + 5)} (hc : ContinuousAt c P1')
    (sd : ∀ᶠ P in 𝓝 (thn h0 c P1'), Star h0 P ∧ Verts h0 P (w P) inc) (oc : OC θ h0 d q W Δ (w (thn h0 c P1')) (thn h0 c P1') G)
    (mat : ∀ᶠ x : (I → EV (r + 5)) × (I → EV (r + 5)) in 𝓝 (P1', G), ∀ S : Set (Kc r I V J A ⊕ (V ⊕ I)),
      LinearIndependent ℝ (fun a : S => lA (htE θ d) q (coE (I := I) (V := V) θ d A) (cA (θ (one, 0)) (w (thn h0 c x.1)) (thn h0 c x.1) x.2) a) ↔
        LinearIndependent ℝ (fun a : S => lA (htE θ d) q (coE (I := I) (V := V) θ d A) (cA (θ (one, 0)) (w (thn h0 c P1')) (thn h0 c P1') G) a)) :
    ∀ᶠ P in 𝓝 (thn h0 c P1'), (Star h0 P ∧ Verts h0 P (w P) inc) ∧ OC θ h0 d q W Δ (w P) P G ∧ SameL (wl d q A (cf θ (w P) P G)) (wl d q A (cf θ (w (thn h0 c P1')) (thn h0 c P1') G)) := by
  classical
  obtain ⟨P1, hP1⟩ : ∃ P1, thn h0 c P1' = P1 := ⟨_, rfl⟩
  rw [hP1] at sd oc mat ⊢
  obtain ⟨S1, A1⟩ := sd.self_of_nhds
  have : NeZero nb := ⟨by have := (nb3 Pa).1; omega⟩
  have : Finite (Ix nb (2 * A.hh + 1) Empty r (Kp r J ⊕ (V ⊕ I))) := finite_Ix _ _ _ _ _
  have o0 : h0 ⬝ᵥ θ (one, 0) < 0 := by have h : 0 < -(h0 ⬝ᵥ θ (one, 0)) := h00.1
                                       linarith
  have hne : Nonempty J := by
    have : Nonempty I := by
      by_contra k
      have := not_nonempty_iff.1 k
      obtain ⟨y, y0, y1, -⟩ := star_ne (n := r + 3) (by omega) S1
      exact y0 (S1.pt y y1 fun e => isEmptyElim e)
    obtain ⟨e⟩ := this
    obtain ⟨j, -⟩ := Pn.sur (.inr e)
    exact ⟨j⟩
  have ocO := oc_open (θ := θ) (h0 := h0) (d := d) (q := q) (y := w) (P := fun P => P) (G := fun _ => G) wc.continuousAt continuousAt_id continuousAt_const o0.ne oc
  have hD : Hts (Δ : ℝ) (dg d q (cf θ (w P1) P1 G)) := oc.ht
  have t := thin (Ab := absE (I := I) (V := V) (θ := θ) (d := d) (A := A)) (b := bE θ) (o := θ (one, 0)) (q := q) (T := fun j (k : Kc r I V J A) => Tab d q A j k.1) (h0 := h0)
    (fun j => by obtain ⟨k, k1, k2⟩ := tab_ne (q := q) (A := A) j; exact ⟨⟨k, k1⟩, k2⟩) Pn.sur (wf := w) (c := c) (P1' := P1') (P1 := P1) (G1 := G) hP1 wmod wc.continuousAt hc
    ((og_open oc.og).mono fun g h => pt_of_og Pn.sep Pn.s01 Pa h) (fun e => (oc.inn e).o)
    (fun e k => inn_pos (C := V ⊕ I) (g := fun _ => 0) Pn.s01 Pa hD (oc.inn e) k.2)
    (fun n n0 hn => by
      obtain ⟨j0, hj⟩ := loc1_m Pn.sep Pn.s01 Pa hD (pf_ne (θ := θ) n0) (ph_nn hn)
      refine ⟨j0, fun k hk H H' e => congrArg θ (hj k.1 k.2 ?_ _ _ _ _ (by show H j0 - _ = H' j0 - _; rw [e]))⟩
      have := lA_eq (θ := θ) (d := d) (q := q) (A := A) (cA (θ (one, 0)) (w P1) P1 G) (.inl k)
      have h2 : n ⬝ᵥ lA (htE θ d) q (coE (I := I) (V := V) θ d A) (cA (θ (one, 0)) (w P1) P1 G) (.inl k) = 0 := hk
      rw [this] at h2; exact h2)
    (fun e f => (A1.tab e f).1) oc.gn (fun e => by obtain ⟨f, hf⟩ := Ic.ex e; exact ⟨f, (A1.tab e f).2.2 hf⟩)
    (sd.mono fun P h e f hf => (h.2.tab e f).2.2 ((A1.tab e f).2.1 hf))
    (fun n n0 hn e e' h1 h2 => apart_m (y := w P1) o0.ne A1.gen (fun e => (oc.inn e).o) (fun e => gA_zero (oc.inn e).o.ne' (G e)) oc.up oc.s2 oc.s3
      (one_pos Pa hD (pf_ne (θ := θ) n0) (ph_nn hn)) (fun f => hn (.inr (.inl f))) h1 h2) mat
  have cc : ContinuousAt (fun P => cA (θ (one, 0)) (w P) P G) P1 := continuousAt_pi.2 fun a =>
    cf_at (θ := θ) (y := w) (P := fun P => P) (G := fun _ => G) wc.continuousAt continuousAt_id continuousAt_const (fun e => (oc.inn e).o.ne') a
  have cl : ContinuousAt (fun P => lA (htE θ d) q (coE (I := I) (V := V) θ d A) (cA (θ (one, 0)) (w P) P G)) P1 :=
    ContinuousAt.comp (g := fun g => lA (htE θ d) q (coE (I := I) (V := V) θ d A) g) (f := fun P => cA (θ (one, 0)) (w P) P G) (lA_at (θ := θ) (d := d) (q := q) (A := A) oc.og.b) cc
  have L := cl.eventually (lc _ (list_span Pa oc.og))
  filter_upwards [t, L, sd, ocO] with P t1 l1 s1 o1
  obtain ⟨l2, l3⟩ := l1 t1
  refine ⟨s1, o1, ?_, ?_⟩
  · intro φ hφ
    have e : ∀ x, dv (φ.comp θ.symm.toLinearMap) ⬝ᵥ lA (htE θ d) q (coE (I := I) (V := V) θ d A) (cA (θ (one, 0)) (w P) P G) x = φ (wl d q A (cf θ (w P) P G) (em A x)) := fun x => by
      rw [dv_dot, lA_eq]; show φ (θ.symm (θ _)) = _; rw [LinearEquiv.symm_apply_apply]; rfl
    obtain ⟨z, hz⟩ := l3 (dv (φ.comp θ.symm.toLinearMap)) fun x => by
      have := e x
      show 0 ≤ dv (φ.comp θ.symm.toLinearMap) ⬝ᵥ lA (htE θ d) q (coE (I := I) (V := V) θ d A) (cA (θ (one, 0)) (w P) P G) x
      rw [this]; exact hφ _
    refine ⟨pf θ z, fun i => ph_nn (g := cA (θ (one, 0)) (w P1) P1 G) (fun x => (hz x).1) i, fun i => ?_⟩
    obtain ⟨x, rfl⟩ := em_sur A i
    have := (hz x).2
    rw [lA_eq] at this
    exact this.trans (by rw [← e x])
  · intro φ hφ
    have e : ∀ x, dv (φ.comp θ.symm.toLinearMap) ⬝ᵥ lA (htE θ d) q (coE (I := I) (V := V) θ d A) (cA (θ (one, 0)) (w P1) P1 G) x = φ (wl d q A (cf θ (w P1) P1 G) (em A x)) := fun x => by
      rw [dv_dot, lA_eq]; show φ (θ.symm (θ _)) = _; rw [LinearEquiv.symm_apply_apply]; rfl
    obtain ⟨z, hz⟩ := l2 (dv (φ.comp θ.symm.toLinearMap)) fun x => by rw [e x]; exact hφ _
    refine ⟨pf θ z, fun i => ph_nn (g := cA (θ (one, 0)) (w P) P G) (fun x => (hz x).1) i, fun i => ?_⟩
    obtain ⟨x, rfl⟩ := em_sur A i
    have := (hz x).2
    have e2 := lA_eq (θ := θ) (d := d) (q := q) (A := A) (cA (θ (one, 0)) (w P) P G) x
    have h3 : z ⬝ᵥ lA (htE θ d) q (coE (I := I) (V := V) θ d A) (cA (θ (one, 0)) (w P) P G) x = 0 ↔ φ (wl d q A (cf θ (w P1) P1 G) (em A x)) = 0 := this.trans (by rw [← e x])
    rw [e2] at h3
    exact h3

end

theorem oneWin (r : ℕ) : OneWin r := by
  intro I V J _ _ _ θ h0 d q W Δ B nb A Pn Pa h00 inc Ic w wmod wc c P0 hc ev G0 oc N oN xN
  have : NeZero nb := ⟨by have := (nb3 Pa).1; omega⟩
  have : Finite (Ix nb (2 * A.hh + 1) Empty r (Kp r J ⊕ (V ⊕ I))) := finite_Ix _ _ _ _ _
  have o0 : h0 ⬝ᵥ θ (one, 0) < 0 := by have h : 0 < -(h0 ⬝ᵥ θ (one, 0)) := h00.1
                                       linarith
  have tc : ∀ {P : I → EV (r + 5)}, ContinuousAt c P → ContinuousAt (thn h0 c) P := fun {P} h => continuousAt_pi.2 fun e =>
    ((continuous_apply e).continuousAt).add (((continuousAt_pi.1 h) e).smul continuousAt_const)
  let Φ : (I → EV (r + 5)) × (I → EV (r + 5)) → Kc r I V J A ⊕ (V ⊕ I) → EV (r + 5) := fun x => lA (htE θ d) q (coE (I := I) (V := V) θ d A) (cA (θ (one, 0)) (w (thn h0 c x.1)) (thn h0 c x.1) x.2)
  let good : (I → EV (r + 5)) × (I → EV (r + 5)) → Prop := fun x => x.1 ∈ N ∧ ContinuousAt c x.1 ∧ (∀ᶠ P in 𝓝 (thn h0 c x.1), Star h0 P ∧ Verts h0 P (w P) inc) ∧ OC θ h0 d q W Δ (w (thn h0 c x.1)) (thn h0 c x.1) x.2
  have c1 : ContinuousAt (fun x : (I → EV (r + 5)) × (I → EV (r + 5)) => x.1) (P0, G0) := continuousAt_fst
  have T0 : ContinuousAt (fun x : (I → EV (r + 5)) × (I → EV (r + 5)) => thn h0 c x.1) (P0, G0) := ContinuousAt.comp (f := fun x : (I → EV (r + 5)) × (I → EV (r + 5)) => x.1) (tc hc.self_of_nhds) c1
  have g0 : ∀ᶠ x in 𝓝 (P0, G0), good x := by
    filter_upwards [c1.eventually (oN.mem_nhds xN), c1.eventually hc, T0.eventually ev.eventually_nhds,
      oc_open (y := fun x : (I → EV (r + 5)) × (I → EV (r + 5)) => w (thn h0 c x.1)) (P := fun x => thn h0 c x.1) (G := fun x => x.2) (wc.continuousAt.comp T0) T0 continuousAt_snd o0.ne oc] with x a b c d
    exact ⟨a, b, c, d⟩
  have cΦ : ∀ᶠ x in 𝓝 (P0, G0), ContinuousAt Φ x := g0.mono fun x hx => by
    have T1 : ContinuousAt (fun x : (I → EV (r + 5)) × (I → EV (r + 5)) => thn h0 c x.1) x := ContinuousAt.comp (f := fun x : (I → EV (r + 5)) × (I → EV (r + 5)) => x.1) (tc hx.2.1) continuousAt_fst
    have cc : ContinuousAt (fun x : (I → EV (r + 5)) × (I → EV (r + 5)) => cA (θ (one, 0)) (w (thn h0 c x.1)) (thn h0 c x.1) x.2) x := continuousAt_pi.2 fun a =>
      cf_at (θ := θ) (y := fun x : (I → EV (r + 5)) × (I → EV (r + 5)) => w (thn h0 c x.1)) (P := fun x => thn h0 c x.1) (G := fun x => x.2) (wc.continuousAt.comp T1) T1 continuousAt_snd (fun e => (hx.2.2.2.inn e).o.ne') a
    exact ContinuousAt.comp (g := fun g => lA (htE θ d) q (coE (I := I) (V := V) θ d A) g) (lA_at hx.2.2.2.og.b) cc
  obtain ⟨x1, p1, m1⟩ := li_const Φ (P0, G0) cΦ (fun x => ∀ᶠ y in 𝓝 x, good y) g0.eventually_nhds
  -- a rational G near
  obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff.1 (p1.and m1).eventually_nhds
  have rat : ∀ e i, ∃ a : ℚ, |(a : ℝ) - x1.2 e i| < ε := fun e i => by
    obtain ⟨a, a1, a2⟩ := exists_rat_btwn (show x1.2 e i - ε < x1.2 e i + ε by linarith)
    exact ⟨a, abs_lt.2 ⟨by linarith, by linarith⟩⟩
  choose a ha using rat
  let G : I → EV (r + 5) := fun e i => a e i
  have near : ∀ᶠ y in 𝓝 ((x1.1, G) : (I → EV (r + 5)) × (I → EV (r + 5))), good y ∧ ∀ S : Set (Kc r I V J A ⊕ (V ⊕ I)), LinearIndependent ℝ (fun a : S => Φ y a) ↔ LinearIndependent ℝ (fun a : S => Φ x1 a) :=
    hε (y := (x1.1, G)) (by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨by rw [dist_self]; exact ε0, (dist_pi_lt_iff ε0).2 fun e => (dist_pi_lt_iff ε0).2 fun i => ha e i⟩)
  have cG : ContinuousAt (fun P' : I → EV (r + 5) => ((P', G) : (I → EV (r + 5)) × (I → EV (r + 5)))) x1.1 := (continuous_id.prodMk continuous_const).continuousAt
  refine ⟨x1.1, near.self_of_nhds.1.1, G, fun e i => ⟨a e i, rfl⟩, (cG.eventually near.eventually_nhds).mono fun P' h => ?_⟩
  obtain ⟨⟨-, b1, b2, b3⟩, b4⟩ := h.self_of_nhds
  exact near_one Pn Pa h00 Ic wmod wc b1 b2 b3 (h.mono fun y hy S => (hy.2 S).trans (b4 S).symm)

end PT4.Fdm.W
