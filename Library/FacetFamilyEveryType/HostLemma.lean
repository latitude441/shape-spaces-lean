/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetFamilyEveryType.Reghost
public import Library.FacetFamilyEveryType.Windense

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
`PT4.Fr.FamHostR`: the host lemma for families with regular vertices.
Near a dense open set of stars there is ONE full box in which each family of stars, regular over Q, over any non-empty basic set S is served, for each N, by hosts whose vertices are regular over Q in the point of S up to positive factors. `famHost'`: the form with fields again, by `PT4.Fr.fam_of_famR`.
The vertices go back from the window frame by M(y)^(-1), M(y) = L_(h y) with entries regular in y (`gl_R`).

Notes on the statements. `WGoodR` is `WGoodF` with `FServedR`. No hypothesis, no cited theorem, no table.

=== STATEMENTS
* winDenseR, frame_goodR, famHostR : The host lemma for families with regular vertices: `FamHostR` holds (`famHostR`). Near a dense set of stars, with a full box around each, every regular family of stars over every non-empty basic set S is served, for each N, by hosts whose vertices are regular functions of the point of S up to positive factors.
* good_atR : One lattice near P1 = P1' + c(P1') tau, hence a good star
-/

/-! # Facet family every type: host lemma

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology PT4.Ari

open PT4.Fp (Reg)

namespace PT4.Fm

open PT4.Fr (FServedR FGoodStarR FamHostR)

section

open PT4.Fv (E5)

open PT4.Pa PT4.Pc

open PT4.Fk (dv dv_dot vd vd_apply)

open PT4.Fa (RR reg_rq Reg.one Reg.zero)

open PT4.Pb hiding Pn4

/-- `WGoodF` with regular vertices -/
def WGoodR {I : Type} [Fintype I] (P : I → E5) : Prop :=
  Star (-tauv) P ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ (s : Type) [Fintype s] (E H : Finset (MvPolynomial s ℚ)), (Basic E H).Nonempty → ∀ (N : ℕ) (p : Basic E H → I → E5),
    (∀ e a, Reg E H fun y => p y e a) → (∀ y e a, |p y e a - P e a| < ε) → FServedR E H N (fun _ => -tauv) p

section

variable {I V : Type} [Fintype I] [Fintype V] {m : ℕ} [NeZero (7 * m + 2)] {K γ : ℝ} {u z : Fin m → ℝ} {q : Fin m → Option (V ⊕ I)} {inc : V → I → Prop} {w : (I → E5) → V → E5} {c : (I → E5) → I → ℝ}

/-- one lattice near P1 = P1' + c(P1') tau, hence a good star -/
theorem good_atR (Pn : Pn4 K γ u z q) (al : IsRat K ∧ (∀ j, IsRat (u j)) ∧ ∀ j, IsRat (z j))
    (wmod : ∀ (p : I → E5) (d : I → ℝ), w (fun e => p e + d e • tauv) = w p) (wc : Continuous w) (wa : ∀ (σ : Type) (E H : Finset (MvPolynomial σ ℚ)) (p : Basic E H → I → E5), (∀ e a, Reg E H fun y => p y e a) → ∀ f a, Reg E H fun y => w (p y) f a)
    {P1' : I → E5} {G : I → Fin 3 → ℝ} (Ga : ∀ e i, IsRat (G e i)) (hc : ContinuousAt c P1') (sd : ∀ᶠ P in 𝓝 (thn c P1'), Star (-tauv) P ∧ Verts P (w P) inc) (oc : OC K u z q (w (thn c P1')) (thn c P1') G)
    (mat : ∀ᶠ x : (I → E5) × (I → Fin 3 → ℝ) in 𝓝 (P1', G), ∀ A : Set (Nm m (V ⊕ I)), LinearIndependent ℝ (fun a : A => x4 K u z q (cfg (fun f => nor (w (thn c x.1) f)) (thn c x.1) x.2) a) ↔
      LinearIndependent ℝ (fun a : A => x4 K u z q (cfg (fun f => nor (w (thn c P1') f)) (thn c P1') G) a)) : WGoodR (thn c P1') := by
  obtain ⟨P1, hP1⟩ : ∃ P1, thn c P1' = P1 := ⟨_, rfl⟩
  rw [hP1] at sd oc mat ⊢
  obtain ⟨S1, A1⟩ := sd.self_of_nhds
  let wf : (I → E5) → V → Fin 4 → ℝ := fun P f => nor (w P f)
  have wfc : ContinuousAt wf P1 := continuousAt_pi.2 fun f => nor_at ((continuousAt_pi.1 wc.continuousAt) f) (oc.y4 f).ne'
  have t := thin Pn (wf := wf) (c := c) (G1 := G) hP1 (fun P d => by funext f; show nor (w _ f) = nor (w P f); rw [wmod]) wfc hc oc.good oc.pos oc.slo oc.core (fun e f => (oc.tab A1 e f).1) oc.gn
    (fun e => by obtain ⟨f, hf⟩ := A1.ex e; exact ⟨f, (oc.tab A1 e f).2.2 hf⟩) (by
      filter_upwards [sd, oc_open (y := w) (P := fun P => P) (G := fun _ => G) wc.continuousAt continuousAt_id continuousAt_const oc] with P h1 h2 e f h
      exact (h2.tab h1.2 e f).2.2 ((oc.tab A1 e f).2.1 h)) (fun n n0 hn e e' h1 h2 => apart Pn oc A1 n n0 hn e e' h1 h2) mat
  have cf := cfg_at (y := w) (P := fun P => P) (G := fun _ => G) wc.continuousAt continuousAt_id continuousAt_const (fun f => (oc.y4 f).ne') fun e => (oc.pos e).ne'
  have L := ((x4_c K u z q).continuousAt.comp cf).eventually (lc (x4 K u z q (cfg (fun f => nor (w P1 f)) P1 G)) fun D hD => by
    have := x4_span Pn oc.good (vd D) hD
    ext i
    have := LinearMap.congr_fun this (Pi.single i 1)
    simpa [vd_apply] using this)
  have ev := (t.and L).and (sd.and (oc_open (y := w) (P := fun P => P) (G := fun _ => G) wc.continuousAt continuousAt_id continuousAt_const oc))
  obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff.1 ev
  refine ⟨S1, ε, ε0, fun σ _ E0 H0 hne N P' Pa near => ?_⟩
  have H := fun j => hε (y := P' j) ((dist_pi_lt_iff ε0).2 fun e => (dist_pi_lt_iff ε0).2 fun a => near j e a)
  have oc' := fun j => (H j).2.2
  have A' := fun j => (H j).2.1.2
  have l1 := fun j => (H j).1.2 (H j).1.1
  refine host_servedR hne N Pn al.1 al.2.1 al.2.2 (fun j f => nor (w (P' j) f)) P' (fun _ => G) inc ?_ (fun j => (oc' j).good) ?_ (fun j f => rfl) (fun j => (H j).2.1.1) (fun j => (oc' j).pos)
    (fun j v hv => tau_core Pn (oc' j).good v hv) (fun j => (oc' j).core) (fun j => (oc' j).gn) (fun j => (oc' j).g3) (fun j => (oc' j).tab (A' j)) (fun j => (oc' j).gen (A' j)) A1.incI A1.two A1.ex (some_e S1)
  · rintro (f | e) i
    · exact reg_nor (wa σ E0 H0 P' Pa f) (fun j => ((oc' j).y4 f).ne') i
    · exact reg_geo (Pa e) (Ga e) (fun j => ((oc' j).pos e).ne') i
  · intro s s' φ hφ
    obtain ⟨n1, h1⟩ := (l1 s).2 (dv φ) fun v => by rw [dv_dot]; exact hφ v
    obtain ⟨n2, h2⟩ := (l1 s').1 n1 fun v => (h1 v).1
    refine ⟨vd n2, fun v => (h2 v).1, fun v => ?_⟩
    rw [vd_apply]
    refine (h2 v).2.trans ((h1 v).2.trans ?_)
    rw [dv_dot]; rfl

end

/-- the density step -/
theorem winDenseR : ∀ (I : Type) [Fintype I] (P0 : I → E5) (c : (I → E5) → I → ℝ), (∀ᶠ P in 𝓝 P0, ContinuousAt c P) → InWinR (thn c P0) → P0 ∈ _root_.closure (interior {P : I → E5 | WGoodR (thn c P)}) := by
  intro I _ P0 c hc h
  obtain ⟨V, iV, inc, w, wmod, wc, wa, ev⟩ := star_dataF h.1
  obtain ⟨m, K, γ, u, z, q, G0, Pn, al, oc⟩ := win_data ev.self_of_nhds.2 h
  have : NeZero (7 * m + 2) := ⟨by omega⟩
  have tc : ∀ {P : I → E5}, ContinuousAt c P → ContinuousAt (thn c) P := fun {P} h => continuousAt_pi.2 fun e =>
    ((continuous_apply e).continuousAt).add (((continuousAt_pi.1 h) e).smul continuousAt_const)
  rw [mem_closure_iff]
  intro N oN xN
  let Φ : (I → E5) × (I → Fin 3 → ℝ) → Nm m (V ⊕ I) → E5 := fun x => x4 K u z q (cfg (fun f => nor (w (thn c x.1) f)) (thn c x.1) x.2)
  let good : (I → E5) × (I → Fin 3 → ℝ) → Prop := fun x => x.1 ∈ N ∧ ContinuousAt c x.1 ∧ (∀ᶠ P in 𝓝 (thn c x.1), Star (-tauv) P ∧ Verts P (w P) inc) ∧ OC K u z q (w (thn c x.1)) (thn c x.1) x.2
  have c1 : ContinuousAt (fun x : (I → E5) × (I → Fin 3 → ℝ) => x.1) (P0, G0) := continuousAt_fst
  have T0 : ContinuousAt (fun x : (I → E5) × (I → Fin 3 → ℝ) => thn c x.1) (P0, G0) := ContinuousAt.comp (f := fun x : (I → E5) × (I → Fin 3 → ℝ) => x.1) (tc hc.self_of_nhds) c1
  have g0 : ∀ᶠ x in 𝓝 (P0, G0), good x := by
    filter_upwards [c1.eventually (oN.mem_nhds xN), c1.eventually hc, T0.eventually ev.eventually_nhds,
      oc_open (y := fun x : (I → E5) × (I → Fin 3 → ℝ) => w (thn c x.1)) (P := fun x => thn c x.1) (G := fun x => x.2) (wc.continuousAt.comp T0) T0 continuousAt_snd oc] with x a b c d
    exact ⟨a, b, c, d⟩
  have cΦ : ∀ᶠ x in 𝓝 (P0, G0), ContinuousAt Φ x := g0.mono fun x hx => by
    have T1 : ContinuousAt (fun x : (I → E5) × (I → Fin 3 → ℝ) => thn c x.1) x := ContinuousAt.comp (f := fun x : (I → E5) × (I → Fin 3 → ℝ) => x.1) (tc hx.2.1) continuousAt_fst
    exact (x4_c K u z q).continuousAt.comp (cfg_at (y := fun x : (I → E5) × (I → Fin 3 → ℝ) => w (thn c x.1)) (P := fun x => thn c x.1) (G := fun x => x.2) (wc.continuousAt.comp T1) T1 continuousAt_snd (fun f => (hx.2.2.2.y4 f).ne') fun e => (hx.2.2.2.pos e).ne')
  obtain ⟨x1, p1, m1⟩ := li_const Φ (P0, G0) cΦ (fun x => ∀ᶠ y in 𝓝 x, good y) g0.eventually_nhds
  -- a rational G near
  obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff.1 (p1.and m1).eventually_nhds
  have rat : ∀ e i, ∃ a : ℚ, |(a : ℝ) - x1.2 e i| < ε := fun e i => by
    obtain ⟨a, a1, a2⟩ := exists_rat_btwn (show x1.2 e i - ε < x1.2 e i + ε by linarith)
    exact ⟨a, abs_lt.2 ⟨by linarith, by linarith⟩⟩
  choose a ha using rat
  let G : I → Fin 3 → ℝ := fun e i => a e i
  have near : ∀ᶠ y in 𝓝 ((x1.1, G) : (I → E5) × (I → Fin 3 → ℝ)), good y ∧ ∀ A : Set (Nm m (V ⊕ I)), LinearIndependent ℝ (fun a : A => Φ y a) ↔ LinearIndependent ℝ (fun a : A => Φ x1 a) :=
    hε (y := (x1.1, G)) (by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨by rw [dist_self]; exact ε0, (dist_pi_lt_iff ε0).2 fun e => (dist_pi_lt_iff ε0).2 fun i => ha e i⟩)
  have cG : ContinuousAt (fun P' : I → E5 => ((P', G) : (I → E5) × (I → Fin 3 → ℝ))) x1.1 := (continuous_id.prodMk continuous_const).continuousAt
  have fin : ∀ᶠ P' in 𝓝 x1.1, WGoodR (thn c P') := (cG.eventually near.eventually_nhds).mono fun P' h => by
    obtain ⟨⟨-, b1, b2, b3⟩, b4⟩ := h.self_of_nhds
    exact good_atR Pn al wmod wc wa (fun e i => ⟨a e i, rfl⟩) b1 b2 b3 (h.mono fun y hy A => (hy.2 A).trans (b4 A).symm)
  exact ⟨x1.1, near.self_of_nhds.1.1, mem_interior_iff_mem_nhds.2 fin⟩

end

section

open PT4.Fv PT4.Pa PT4.Fp PT4.Fa

open PT4.Fk (dv vd dv_dot vd_apply)

open PT4.Pb (tauv push thn)

open PT4.Pf

/-- A FRAME CARRIES A GOOD STAR TO A GOOD STAR, for families, with one box for all S, N -/
theorem frame_goodR {I : Type} [Fintype I] {A : Fin 5 → Fin 5 → ℝ} {a : ℝ} (hA : ∀ i j, IsRat (A i j)) (ha : IsRat a) (a0 : 0 < a) {h0 : E5}
    (hd : (fr A a h0).det ≠ 0) {p : I → E5} (H : WGoodR (psh (fr A a h0) p)) : FGoodStarR h0 p := by
  obtain ⟨St, ε, ε0, Sv⟩ := H
  constructor
  · obtain ⟨L, hL⟩ := leq hd
    exact star_gl St L a0 (fun y => by rw [hL]; exact fr_h A a0.ne' h0 y) fun e y => by rw [hL]; exact psh_dot hd p e y
  have ev : ∀ᶠ x : E5 × (I → E5) in 𝓝 (h0, p), (fr A a x.1).det ≠ 0 ∧ dist (psh (fr A a x.1) x.2) (psh (fr A a h0) p) < ε := by
    have c1 : ContinuousAt (fun x : E5 × (I → E5) => psh (fr A a x.1) x.2) (h0, p) :=
      cmp (fun x : (((Fin 5 → Fin 5 → ℝ) × ℝ) × E5) × (I → E5) => psh (fr x.1.1.1 x.1.1.2 x.1.2) x.2) (fun x : E5 × (I → E5) => (((A, a), x.1), x.2)) (h0, p) (psh_cont a0.ne' hd p) (by fun_prop)
    have c2 : ContinuousAt (fun x : E5 × (I → E5) => fr A a x.1) (h0, p) :=
      cmp (fun x : ((Fin 5 → Fin 5 → ℝ) × ℝ) × E5 => fr x.1.1 x.1.2 x.2) (fun x : E5 × (I → E5) => ((A, a), x.1)) (h0, p) (fr_cont a0.ne' h0) (by fun_prop)
    have c3 : ContinuousAt (fun x : E5 × (I → E5) => (fr A a x.1).det) (h0, p) :=
      cmp Matrix.det (fun x : E5 × (I → E5) => fr A a x.1) (h0, p) (continuous_id.matrix_det).continuousAt c2
    exact (c3.eventually_ne hd).and (c1.eventually (Metric.ball_mem_nhds _ ε0))
  obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff.1 ev
  refine ⟨δ, δ0, fun s _ E H hne N h q ah aq nh nq => ?_⟩
  have near : ∀ j, (fr A a (h j)).det ≠ 0 ∧ dist (psh (fr A a (h j)) (q j)) (psh (fr A a h0) p) < ε := fun j => by
    refine hδ (y := (h j, q j)) ?_
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨(dist_pi_lt_iff δ0).2 fun i => nh j i, (dist_pi_lt_iff δ0).2 fun e => (dist_pi_lt_iff δ0).2 fun i => nq j e i⟩
  have Mr : ∀ i j, Reg E H fun y => fr A a (h y) i j := reg_fr hA ha a0.ne' ah
  refine gl_R (Sv s E H hne N (fun j => psh (fr A a (h j)) (q j)) (fun e i => ?_) fun j e i => ?_) (M := fun y => fr A a (h y)) (fun j => (near j).1) Mr (fun _ => a) (fun _ _ => 1) (fun _ => a0) (fun _ _ => one_pos)
    (fun j y => fr_h A a0.ne' (h j) y) fun j e y => by rw [one_mul]; exact psh_dot (near j).1 (q j) e y
  · simp only [psh, inv_iv]
    show Reg E H fun y => ∑ l, q y e l * iv (fr A a (h y)) l i
    exact Reg.sum _ fun l => (aq e l).mul (Reg.iv Mr (fun j => (near j).1) l i)
  · exact (dist_pi_lt_iff ε0).1 ((dist_pi_lt_iff ε0).1 (near j).2 e) i

/-- THE HOST LEMMA FOR FAMILIES, WITH REGULAR VERTICES -/
theorem famHostR : FamHostR := by
  have wd := winDenseR
  have wo := inWinOpenR
  have fe := frameExR
  intro I _ h0 p0 c hc hs
  obtain ⟨L, a, a0, hL, hW⟩ := fe I h0 _ hs
  -- the matrix of L is the frame of h0
  let A : Fin 5 → Fin 5 → ℝ := LinearMap.toMatrix' L.toLinearMap
  have LA : ∀ y, L y = Matrix.of A *ᵥ y := fun y => (LinearMap.toMatrix'_mulVec L.toLinearMap y).symm
  have frA : fr A a h0 = Matrix.of A := by
    have t : ∀ j, ∑ l, tauv l * A l j = -(h0 j / a) := fun j => by
      have := hL (Pi.single j 1)
      rw [LA, dotProduct_mulVec, dotProduct_single, dotProduct_single, mul_one, mul_one] at this
      rw [this]; show (tauv ᵥ* Matrix.of A) j = _; field_simp
    ext i j; simp [fr, t]
  have dA : (fr A a h0).det ≠ 0 := by
    rw [frA]
    have : IsUnit (LinearMap.toMatrix' L.toLinearMap).det := by rw [LinearMap.det_toMatrix']; exact LinearEquiv.isUnit_det' L
    exact this.ne_zero
  have e1 : ∀ q : I → E5, push L q = psh (fr A a h0) q := fun q => funext fun e => vext fun z => by
    have h1 : push L q e ⬝ᵥ z = q e ⬝ᵥ L.symm z := dv_dot _ _
    rw [h1, psh_dot dA q e (L.symm z), frA, ← LA, LinearEquiv.apply_symm_apply]
  rw [e1] at hW
  -- a rational frame near it
  obtain ⟨A1, b, hA, ha, b0, dB, bW⟩ : ∃ (A1 : Fin 5 → Fin 5 → ℝ) (b : ℝ), (∀ i j, IsRat (A1 i j)) ∧ IsRat b ∧ 0 < b ∧ (fr A1 b h0).det ≠ 0 ∧ InWinR (psh (fr A1 b h0) fun e => p0 e + c p0 e • h0) := by
    obtain ⟨⟨A', a'⟩, h⟩ := dns.mem_nhds (show {x : (Fin 5 → Fin 5 → ℝ) × ℝ | 0 < x.2 ∧ (fr x.1 x.2 h0).det ≠ 0 ∧ InWinR (psh (fr x.1 x.2 h0) fun e => p0 e + c p0 e • h0)} ∈ 𝓝 (A, a) by
      have c1 : ContinuousAt (fun x : (Fin 5 → Fin 5 → ℝ) × ℝ => fr x.1 x.2 h0) (A, a) :=
        cmp (fun x : ((Fin 5 → Fin 5 → ℝ) × ℝ) × E5 => fr x.1.1 x.1.2 x.2) (fun x : (Fin 5 → Fin 5 → ℝ) × ℝ => (x, h0)) (A, a) (fr_cont a0.ne' h0) (by fun_prop)
      have c2 : ContinuousAt (fun x : (Fin 5 → Fin 5 → ℝ) × ℝ => psh (fr x.1 x.2 h0) fun e => p0 e + c p0 e • h0) (A, a) :=
        cmp (fun x : (((Fin 5 → Fin 5 → ℝ) × ℝ) × E5) × (I → E5) => psh (fr x.1.1.1 x.1.1.2 x.1.2) x.2) (fun x : (Fin 5 → Fin 5 → ℝ) × ℝ => ((x, h0), fun e => p0 e + c p0 e • h0)) (A, a) (psh_cont a0.ne' dA _) (by fun_prop)
      have c3 : ContinuousAt (fun x : (Fin 5 → Fin 5 → ℝ) × ℝ => (fr x.1 x.2 h0).det) (A, a) :=
        cmp Matrix.det (fun x : (Fin 5 → Fin 5 → ℝ) × ℝ => fr x.1 x.2 h0) (A, a) (continuous_id.matrix_det).continuousAt c1
      exact (continuousAt_snd.eventually (lt_mem_nhds a0)).and ((c3.eventually_ne dA).and (c2.eventually (wo I _ hW))))
    exact ⟨fun i j => (A' i j : ℝ), (a' : ℝ), fun i j => ⟨A' i j, rfl⟩, ⟨a', rfl⟩, h⟩
  set B := fr A1 b h0 with hB
  have uB := isUnit_iff_ne_zero.2 dB
  let φ : (I → E5) ≃ₜ (I → E5) :=
    { toFun := psh B
      invFun := fun P e => P e ᵥ* B
      left_inv := fun p => funext fun e => by simp only [psh]; rw [vecMul_vecMul, nonsing_inv_mul _ uB, vecMul_one]
      right_inv := fun p => funext fun e => by simp only [psh]; rw [vecMul_vecMul, mul_nonsing_inv _ uB, vecMul_one]
      continuous_toFun := continuous_pi fun e => Continuous.matrix_vecMul (continuous_apply e) continuous_const
      continuous_invFun := continuous_pi fun e => Continuous.matrix_vecMul (continuous_apply e) continuous_const }
  have hh : h0 ᵥ* B⁻¹ = (-b) • tauv := by
    have : h0 = ((-b) • tauv) ᵥ* B := by
      ext j; rw [smul_vecMul, Pi.smul_apply, hB, fr_tau, smul_eq_mul]; field_simp
    conv_lhs => rw [this]
    rw [vecMul_vecMul, mul_nonsing_inv _ uB, vecMul_one]
  let c' : (I → E5) → I → ℝ := fun P e => -b * c (φ.symm P) e
  have key : ∀ p, thn c' (φ p) = psh B (fun e => p e + c p e • h0) := fun p => funext fun e => by
    show p e ᵥ* B⁻¹ + (-b * c (φ.symm (φ p)) e) • tauv = (p e + c p e • h0) ᵥ* B⁻¹
    rw [φ.symm_apply_apply, add_vecMul, smul_vecMul, hh, smul_smul, mul_comm]
  have cc : ∀ᶠ P in 𝓝 (φ p0), ContinuousAt c' P := by
    have t : Tendsto φ.symm (𝓝 (φ p0)) (𝓝 p0) := by
      have := φ.symm.continuous.tendsto (φ p0); rwa [φ.symm_apply_apply] at this
    filter_upwards [t.eventually hc] with P hP
    have q : ContinuousAt (fun P => c (φ.symm P)) P := ContinuousAt.comp (f := φ.symm) hP φ.symm.continuous.continuousAt
    exact continuousAt_pi.2 fun e => continuousAt_const.mul (continuousAt_pi.1 q e)
  have W := wd I (φ p0) c' cc (by rw [key]; exact bW)
  have W : p0 ∈ φ ⁻¹' _root_.closure (interior {P | WGoodR (thn c' P)}) := W
  rw [φ.preimage_closure, φ.preimage_interior] at W
  refine closure_mono (interior_mono fun p hp => ?_) W
  have hp : WGoodR (thn c' (φ p)) := hp
  rw [key] at hp
  exact frame_goodR hA ha b0 dB hp

end

end PT4.Fm
