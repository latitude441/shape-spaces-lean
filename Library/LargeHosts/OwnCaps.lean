/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.BasicSys.Defs
public import Library.Classes.Lattice
public import Library.Classes.Model
public import Library.DimSix.Main
public import Library.FacetAllDim.Def
public import Library.FacetEveryDimension.BaseDefs
public import Library.FacetEveryDimension.Defs
public import Library.FacetEveryDimension.DenseHost
public import Library.FacetEveryDimension.Host
public import Library.FacetEveryDimension.Onewin
public import Library.FacetEveryDimension.Open
public import Library.FacetEveryDimension.Pol
public import Library.FacetEveryDimension.Rank
public import Library.FacetEveryDimension.Whole
public import Library.FacetEveryDimension.WinDefs
public import Library.FacetEveryType.Alg
public import Library.FacetFamilyDim.Good
public import Library.FacetFamilyDim.Host
public import Library.FacetFamilyDim.HostRank
public import Library.FacetFamilyDim.Known
public import Library.FacetFamilyDim.Lock
public import Library.FacetFamilyDim.Main
public import Library.FacetFamilyDim.Onewin
public import Library.FacetFamilyDim.OpenStar
public import Library.FacetFamilyDim.Serve
public import Library.FacetFamilyDim.Vertex
public import Library.FacetFamilyDim.WinDefs
public import Library.FacetFamilyEveryType.Depth
public import Library.FacetFamilyEveryType.Framered
public import Library.FacetFamilyEveryType.StepDefs
public import Library.FacetLists.Reg
public import Library.NamelessSpaces.HostStrong
public import Library.NamelessSpaces.StrongShape
public import Library.NamelessSpaces.StrongWindow
public import Library.NumberFields.Defs
public import Library.LargeHosts.Strong
public import Library.NamelessSpaces.HostOwn

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
(1) `hostO`. In the construction of the hosts the sign facts say: -h is 0 exactly at the upper caps of the vertices of the star, and p_i is 0 exactly at the upper caps of the vertices on the facet i and at one further upper cap that belongs to i. At all other vectors of the list both are positive. So the facets of -h and of the p_i contain only upper caps.
(2) A change of the space E by a linear bijection with rational matrix, and positive factors at the p_i, multiply the values of -h and p_i at the vertex vectors by positive factors. So the clause is kept.
(3) `families_host_own`. Let h⁰ with the forms p⁰_i + c_i(p⁰)h⁰ be a star. Near p⁰ choose a list for which the star is simple and in general position, a rational form h₁ near h⁰, and coordinates in which the star is in the window. These choices are possible for a dense set of lists, and each such list has a neighbourhood in which the same shape of the window serves. (1) and (2) give the hosts with the clause.

Notes on the statements. No cited theorem. The statement is the theorem on good stars with one more clause in its conclusion; no hypothesis is added.

=== STATEMENTS
* hostO : the hosts of the construction, with the clause that the facets of -h and of the p_i contain only upper caps.
* families_host_own : the theorem on good stars, with this clause and with free sizes.
-/

/-! # Hosts of every large size: the facets of the star contain only caps -/

open Module Matrix Filter Topology PT4.Ari

namespace PT4.Fdm.W.Big
open PT4.Dm PT4.Dm.W PT4.Fdm PT4.Cls PT4.Fdm.W
open PT4.Dim (F5 FF Ix Base one)
open PT4.Arith (Ell)
open PT4.Fp PT4.Fa
open PT4.Fm (IsRat)
open PT4.Pa (iv eqm iv_mul mul_iv box box1 box_nhds)

/-- good stars in the strong sense, with the clause on the upper caps -/
def FGoodStarO {r : ℕ} {I : Type} [Fintype I] (h0 : EV (r + 5)) (p0 : I → EV (r + 5)) : Prop :=
  Dm.Star h0 p0 ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ (s : Type) [Fintype s] (E H : Finset (MvPolynomial s ℚ)), (Basic E H).Nonempty → ∀ (h : Basic E H → EV (r + 5)) (p : Basic E H → I → EV (r + 5)),
    (∀ a, Reg E H fun y => h y a) → (∀ e a, Reg E H fun y => p y e a) → (∀ y a, |h y a - h0 a| < ε) → (∀ y e a, |p y e a - p0 e a| < ε) → FServedO E H h p

/-- the statement of the host theorem in this sense -/
def FamHostO (r : ℕ) : Prop := ∀ (I : Type) [Fintype I] (h0 : EV (r + 5)) (p0 : I → EV (r + 5)) (c : (I → EV (r + 5)) → I → ℝ), (∀ᶠ p in 𝓝 p0, ContinuousAt c p) →
    Dm.Star h0 (fun e => p0 e + c p0 e • h0) → p0 ∈ _root_.closure (interior {p : I → EV (r + 5) | FGoodStarO h0 fun e => p e + c p e • h0})

/-- the hosts of the construction (`hostP`) with the clause on the upper caps.
HAND PROOF. In the proof of `hostP` the sign facts `hh`, `pp` say: -h is 0 exactly at the upper caps of the vertices of the star, and p_e is 0 exactly at the upper caps of the vertices on the facet e and at the further upper cap of e. At all other vectors both are positive (`pos_in`). -/
theorem hostO {r : ℕ} {I V J : Type} [Fintype I] [Fintype V] [Fintype J] (θ : FF r ≃ₗ[ℝ] EV (r + 5)) (h0 : EV (r + 5)) (d : Pd r J) (q : J → V ⊕ I) (W Δ B nb0 nb : ℕ) (A0 : Dat r J nb0) (A : Dat r J nb)
    (Rθ : RatIso θ) (Pn : Pins d q) (sq : ∀ j l, IsRat (d.s j l)) (d12 : ∀ j, 12 ∣ d.u j) (Pr0 : Par d A0 W Δ B) (Pr : Par d A W Δ B) (eka : A.ka = A0.ka) (eρ : A.ρ = A0.ρ) (ehh : A.hh = A0.hh + 20 * r + 20) (eM : ∀ p, A.M p = A0.hh + 10 * jn p)
    (h00 : InnP W (-pf θ h0)) (inc : V → I → Prop) (hI : Inc inc)
    {T : Type} [Fintype T] (Es Hs : Finset (MvPolynomial T ℚ)) (hne : (Basic Es Hs).Nonempty) (y : Basic Es Hs → V → EV (r + 5)) (P G : Basic Es Hs → I → EV (r + 5))
    (ry : ∀ f a, Reg Es Hs fun s => y s f a) (rP : ∀ e a, Reg Es Hs fun s => P s e a) (rG : ∀ e a, Reg Es Hs fun s => G s e a)
    (hS : ∀ s, Star h0 (P s)) (hV : ∀ s, Verts h0 (P s) (y s) inc) (hO : ∀ s, OC θ h0 d q W Δ (y s) (P s) (G s))
    (lat : ∀ s s', SameL (wl d q A (cf θ (y s) (P s) (G s))) (wl d q A (cf θ (y s') (P s') (G s')))) : FServedO Es Hs (fun _ => h0) P := by
  classical
  let g : Basic Es Hs → V ⊕ I → FF r := fun s => cf θ (y s) (P s) (G s)
  have h1 : h0 ⬝ᵥ θ (PT4.Dim.one, 0) < 0 := by have := h00.1; rw [LinearMap.neg_apply] at this; exact neg_pos.1 this
  -- regular
  have a1 : ∀ i, IsRat (θ (PT4.Dim.one, 0) i) := fun i => by rw [one_E]; exact Rθ.e 0 i
  have o0 : ∀ s e, P s e ⬝ᵥ θ (PT4.Dim.one, 0) ≠ 0 := fun s e => ((hO s).inn e).o.ne'
  have aC : ∀ c i, Reg Es Hs fun s => cfg θ (y s) (P s) (G s) c i := fun c i => by
    rcases c with f | e
    · exact ry f i
    · exact (rG e i).sub (((Reg.dot (fun i => rP e i) fun i => rG e i).div (Reg.dot (g := fun _ => θ (PT4.Dim.one, 0)) (fun i => rP e i) fun i => PT4.Fm.reg_rat (a1 i)) fun s => o0 s e).mul (PT4.Fm.reg_rat (a1 i)))
  haveI : Nonempty J := by
    obtain ⟨s0, hs0⟩ := hne
    obtain ⟨e⟩ := star_ne (m := r + 3) (hS ⟨s0, hs0⟩)
    exact ⟨(Pn.sur (.inr e)).choose⟩
  obtain ⟨D, Dok, box⟩ := boxesP Es Hs hne Pr0 Pr eka eρ ehh eM Pn sq d12 g (fun c => (Rθ.bwd (aC c)).1) (fun c => (Rθ.bwd (aC c)).2) (fun s => (hO s).ht) (fun s => (hO s).bd) (fun s => (hO s).pin) lat
  have rΓ := gamReg (E0 := Es) (H0 := Hs) Rθ D.k0 D.b0
  refine ⟨Kp r J ⊕ (V ⊕ I), inferInstance, D, fun _ => (sh r D.k0 D.b0).trans θ, Dok, rΓ, fun N1 M1 hN1 hM1 => ?_⟩
  obtain ⟨f, gg, E, ok, a0, c0, xc, hX, M, H, L, RX, FL⟩ := box N1 M1 hN1 hM1
  let n : ℕ := D.n N1
  let m : ℕ := PT4.Arith.mm M1
  let κ : Type := D.Cp N1 M1
  have nN : N1 < n := by show N1 < N1 + Fintype.card D.Λ + 100 + 1; omega
  obtain ⟨s0⟩ : Nonempty (Basic Es Hs) := hne.to_subtype
  have := (H s0).nn.1; have := (H s0).nn.2
  let U := Ix n m κ r (Kp r J ⊕ (V ⊕ I))
  have : Finite U := finite_Ix n m κ r _
  let _ : Fintype U := Fintype.ofFinite _
  let X : Basic Es Hs → U → FF r := fun s => XX d A q (g s) n m (f s) gg (E s) ok
  let x : Basic Es Hs → U → EV (r + 5) := fun s u => θ (X s u)
  have xc : ∀ s c, x s (.l (.inr c)) = cfg θ (y s) (P s) (G s) c := fun s c => LinearEquiv.apply_symm_apply θ _
  have xf : ∀ s f, x s (.l (.inr (.inl f))) = y s f := fun s f => xc s _
  have xe : ∀ s e, x s (.l (.inr (.inr e))) = geo θ (P s e) (G s e) := fun s e => xc s _
  have co : ∀ i : U, IsC i ∨ ∀ c, i ≠ .l (.inr c) := fun i => by by_cases h : IsC i; exacts [Or.inl h, Or.inr fun c e => h ⟨c, e⟩]
  have hx : ∀ s, PU6.HPoly (x s) := fun s => hpoly_map (H s).hpoly θ
  have o1 : ∀ s e, 0 < P s e ⬝ᵥ θ (PT4.Dim.one, 0) := fun s e => ((hO s).inn e).o
  have gz : ∀ s e, P s e ⬝ᵥ geo θ (P s e) (G s e) = 0 := fun s e => gA_zero (o1 s e).ne' _
  have gh : ∀ s e, h0 ⬝ᵥ geo θ (P s e) (G s e) < 0 := fun s e => by
    have := mul_neg_of_pos_of_neg ((hO s).up e) h1
    rwa [lift, div_mul_cancel₀ _ h1.ne] at this
  let Z0 : Set U := {u | ∃ f, u = .l (.inr (.inl f))}
  let Ze : I → Set U := fun e => {u | (∃ f, u = .l (.inr (.inl f)) ∧ inc f e) ∨ u = .l (.inr (.inr e))}
  have hh : ∀ s u, 0 ≤ (-h0) ⬝ᵥ x s u ∧ ((-h0) ⬝ᵥ x s u = 0 ↔ u ∈ Z0) := by
    intro s u
    rcases co u with ⟨c, rfl⟩ | h
    · rcases c with f | e
      · rw [xf, neg_dotProduct, (hV s).h f, neg_zero]
        exact ⟨le_rfl, fun _ => ⟨f, rfl⟩, fun _ => rfl⟩
      · rw [xe, neg_dotProduct]
        have := neg_pos.2 (gh s e)
        exact ⟨this.le, fun h => absurd h this.ne', fun ⟨f, h⟩ => by cases h⟩
    · have := pos_in (G := g s) Pr (H s).hD Pn.s01 (H s).H h00 u h
      have : 0 < (-h0) ⬝ᵥ x s u := by rw [neg_dotProduct]; exact this
      exact ⟨this.le, fun h => absurd h this.ne', fun ⟨f, e⟩ => absurd e (h _)⟩
  have pp : ∀ s e u, 0 ≤ P s e ⬝ᵥ x s u ∧ (P s e ⬝ᵥ x s u = 0 ↔ u ∈ Ze e) := by
    intro s e u
    rcases co u with ⟨c, rfl⟩ | h
    · rcases c with f | e'
      · rw [xf]
        refine ⟨((hV s).tab e f).1, ((hV s).tab e f).2.trans ⟨fun h => Or.inl ⟨f, rfl, h⟩, fun h => ?_⟩⟩
        rcases h with ⟨f', h, i⟩ | h
        · have : f = f' := Sum.inl_injective (Sum.inr_injective (Ix.l.inj h))
          rw [this]; exact i
        · cases h
      · rw [xe]
        by_cases ee : e' = e
        · subst ee
          rw [gz]; exact ⟨le_rfl, fun _ => Or.inr rfl, fun _ => rfl⟩
        · have : 0 < P s e ⬝ᵥ geo θ (P s e') (G s e') := (hO s).gn e e' ee
          refine ⟨this.le, fun h => absurd h this.ne', fun h => ?_⟩
          rcases h with ⟨f, h, -⟩ | h
          · cases h
          · exact absurd (Sum.inr_injective (Sum.inr_injective (Ix.l.inj h))) ee
    · have : 0 < P s e ⬝ᵥ x s u := pos_in (G := g s) Pr (H s).hD Pn.s01 (H s).H ((hO s).inn e) u h
      refine ⟨this.le, fun h => absurd h this.ne', fun k => ?_⟩
      rcases k with ⟨f, e, -⟩ | e <;> exact absurd e (h _)
  have hE0 : ∀ s, Ext (x s) Z0 := fun s => by
    have h0n : -h0 ≠ 0 := fun h => by rw [neg_eq_zero] at h; rw [h, zero_dotProduct] at h1; exact lt_irrefl _ h1
    have vdn : vd (-h0) ≠ 0 := vd_ne h0n
    have := Ext.of_extreme (hx s) (φ := vd (-h0)) vdn (fun u => (hh s u).1) fun D hD => by
      obtain ⟨y0, y1, y2⟩ := fac_inn (hS s) hI
      obtain ⟨c, hc⟩ := span1 (dv D) h0 fun y' hy' =>
        zero_on (hV s) (fun _ => False) y0 y1 (fun _ h => h.elim) (fun e _ => y2 e) _ (fun f _ => by
          have := hD (.l (.inr (.inl f))) ((hh s _).2.2 ⟨f, rfl⟩)
          rwa [xf, ← dv_dot] at this) y' hy' fun _ h => h.elim
      refine ⟨-c, LinearMap.ext fun z => ?_⟩
      rw [← dv_dot, hc, LinearMap.smul_apply, vd_apply, smul_dotProduct, neg_dotProduct, smul_eq_mul, smul_eq_mul]; ring
    have e : {u | vd (-h0) (x s u) = 0} = Z0 := Set.ext fun u => (hh s u).2
    rwa [e] at this
  have hE1 : ∀ s e, Ext (x s) (Ze e) := fun s e => by
    have pn : P s e ≠ 0 := fun h => by have := o1 s e; rw [h, zero_dotProduct] at this; exact lt_irrefl _ this
    have := Ext.of_extreme (hx s) (φ := vd (P s e)) (vd_ne pn) (fun u => (pp s e u).1) fun D hD => by
      obtain ⟨y0, y1, y2, y3⟩ := (hS s).fac e
      obtain ⟨a, c, hc⟩ := span2 (dv D) h0 (P s e) fun y' h1 h2 =>
        zero_on (hV s) (fun e' => e' = e) y0 y1 (fun _ h => h ▸ y2) (fun e' h => y3 e' h) _ (fun f hf => by
          have := hD (.l (.inr (.inl f))) ((pp s e _).2.2 (Or.inl ⟨f, rfl, hf e rfl⟩))
          rwa [xf, ← dv_dot] at this) y' h1 fun _ h => h ▸ h2
      have := hD (.l (.inr (.inr e))) ((pp s e _).2.2 (Or.inr rfl))
      rw [xe, ← dv_dot, hc, add_dotProduct, smul_dotProduct, smul_dotProduct, gz, smul_zero, add_zero, smul_eq_mul, mul_eq_zero, or_iff_left (gh s e).ne] at this
      rw [this, zero_smul, zero_add] at hc
      exact ⟨c, LinearMap.ext fun z => by rw [← dv_dot, hc, LinearMap.smul_apply, vd_apply, smul_dotProduct]⟩
    have ee : {u | vd (P s e) (x s u) = 0} = Ze e := Set.ext fun u => (pp s e u).2
    rwa [ee] at this
  have inZ : ∀ f e, (Ix.l (Sum.inr (Sum.inl f)) : U) ∈ Ze e ↔ inc f e := fun f e => by
    refine ⟨fun h => ?_, fun h => Or.inl ⟨f, rfl, h⟩⟩
    rcases h with ⟨f', h, i⟩ | h
    · have : f = f' := Sum.inl_injective (Sum.inr_injective (Ix.l.inj h))
      rw [this]; exact i
    · cases h
  have inZ' : ∀ e' e, (Ix.l (Sum.inr (Sum.inr e')) : U) ∈ Ze e ↔ e' = e := fun e' e => by
    refine ⟨fun h => ?_, fun h => Or.inr (by rw [h])⟩
    rcases h with ⟨f', h, i⟩ | h
    · cases h
    · exact Sum.inr_injective (Sum.inr_injective (Ix.l.inj h))
  have big : N1 < Fintype.card U := by
    have : NeZero n := ⟨by omega⟩
    have e : Fintype.card (ZMod n) ≤ Fintype.card U := Fintype.card_le_of_injective (fun t => (Ix.v t : U)) fun a b h => Ix.v.inj h
    rw [ZMod.card] at e; omega
  have ex : (fun y u => (sh r D.k0 D.b0).trans θ (D.lst N1 M1 y u)) = x := funext fun y => funext fun u => congrArg θ (hX y u).symm
  have own : ∀ (y : Basic Es Hs) (u : U), (h0 ⬝ᵥ (sh r D.k0 D.b0).trans θ (D.lst N1 M1 y u) = 0 ∨ ∃ e, P y e ⬝ᵥ (sh r D.k0 D.b0).trans θ (D.lst N1 M1 y u) = 0) → ∃ k, u = .l k := fun y u h => by
    have e0 : (sh r D.k0 D.b0).trans θ (D.lst N1 M1 y u) = x y u := congrFun (congrFun ex y) u
    rw [e0] at h
    rcases h with h | ⟨e, h⟩
    · obtain ⟨f, hf⟩ := (hh y u).2.1 (by rw [neg_dotProduct, h, neg_zero])
      exact ⟨_, hf⟩
    · rcases (pp y e u).2.1 h with ⟨f, hf, -⟩ | hf
      · exact ⟨_, hf⟩
      · exact ⟨_, hf⟩
  refine ⟨inferInstance, big, own, ?_⟩
  rw [ex]
  refine ⟨fun u a => Rθ.fwd (RX u).1 (RX u).2 a, served_ofS s0 (ov := fun y L => ∀ i, y.1 i ∈ L) x {u | ¬ IsC u} Z0 Ze hx (fun s s' φ hφ => ?_) hh hE0 pp hE1 (fun e e' h => ?_) (fun e h => ?_) ?_ ?_ ?_ (fun s z hz hz' => ?_) (fun s z hz => ?_)⟩
  · obtain ⟨ψ, p1, p2⟩ := L s s' (φ.comp θ.toLinearMap) hφ
    exact ⟨ψ.comp θ.symm.toLinearMap, fun u => by simpa [x] using p1 u, fun u => by simpa [x] using p2 u⟩
  · exact (inZ' e e').1 (h ▸ (inZ' e e).2 rfl)
  · have : (Ix.l (Sum.inr (Sum.inr e)) : U) ∈ Z0 := h ▸ (inZ' e e).2 rfl
    obtain ⟨f, hf⟩ := this; cases hf
  · rintro _ ⟨f, rfl⟩ h; exact h ⟨_, rfl⟩
  · rintro e _ (⟨f, rfl, -⟩ | rfl) h <;> exact h ⟨_, rfl⟩
  · rintro _ u' ⟨f, rfl⟩ h
    obtain ⟨e1, e2, ne, i1, i2⟩ := hI.two f
    have m1 := h e1 ((inZ f e1).2 i1)
    have m2 := h e2 ((inZ f e2).2 i2)
    rcases m1 with ⟨f', rfl, -⟩ | rfl
    · have := hI.inj f f' fun e he => (inZ f' e).1 (h e ((inZ f e).2 he))
      rw [this]
    · exact absurd ((inZ' e1 e2).1 m2) ne
  · obtain ⟨c, c0, hc⟩ := (hV s).gen z hz hz'
    let ι : V → U := fun f => .l (.inr (.inl f))
    have ιi : Function.Injective ι := fun f f' h => Sum.inl_injective (Sum.inr_injective (Ix.l.inj h))
    refine ⟨fun u => if h : ∃ f, ι f = u then c h.choose else 0, fun u => ?_, fun u hu => ?_, ?_⟩
    · dsimp only; split_ifs; exacts [c0 _, le_rfl]
    · dsimp only; rw [dite_eq_right]; rintro ⟨f, rfl⟩; exact hu ⟨f, rfl⟩
    · rw [hc]
      have e1 : ∀ f, (if h : ∃ f', ι f' = ι f then c h.choose else 0) = c f := fun f => by
        have h : ∃ f', ι f' = ι f := ⟨f, rfl⟩
        rw [dite_eq_left h, ιi h.choose_spec]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image ι)) (fun u _ hu => by
        dsimp only; rw [dite_eq_right, zero_smul]; rintro ⟨f, rfl⟩; exact hu (Finset.mem_image_of_mem _ (Finset.mem_univ _))), Finset.sum_image fun a _ b _ h => ιi h]
      exact Finset.sum_congr rfl fun f _ => by dsimp only; rw [e1, xf]
  · obtain ⟨s', Φ, hΦ⟩ := fam_lock M H L (E' := EV (r + 5)) (by simp; ring) s z fun T h1 ⟨i, h2, h3⟩ => by
      obtain ⟨φ, hφ⟩ := hz (T.comp θ.symm.toLinearMap) (fun u => by simpa [x] using h1 u) ⟨i, h2, by simpa [x] using h3⟩
      exact ⟨φ, fun u => by simpa [x] using hφ u⟩
    choose l l0 hl using hΦ
    have hz2 : ∀ u, 0 < (l u)⁻¹ ∧ z u = (l u)⁻¹ • (θ.symm.trans Φ) (x s' u) := fun u => by
      refine ⟨inv_pos.2 (l0 u), ?_⟩
      have : (θ.symm.trans Φ) (x s' u) = l u • z u := by show Φ (θ.symm (θ (X s' u))) = _; rw [LinearEquiv.symm_apply_apply]; exact hl u
      rw [this, smul_smul, inv_mul_cancel₀ (l0 u).ne', one_smul]
    refine ⟨s', θ.symm.trans Φ, fun u => (l u)⁻¹, hz2, fun Lf hLf => ?_⟩
    -- the fields: a rational map to R^5 that is injective on the image of the base vectors
    let F : F5 →ₗ[ℝ] EV (r + 5) := Φ.toLinearMap.comp (LinearMap.inl ℝ F5 (Fin r → ℝ))
    obtain ⟨Mq, hMq⟩ := rat_proj F (Φ.injective.comp LinearMap.inl_injective)
    let Ψ : F5 ≃ₗ[ℝ] F5 := LinearEquiv.ofInjectiveEndo ((Matrix.toLin' (Mq.map fun x : ℚ => (x : ℝ))).comp F) hMq
    obtain ⟨lam, hlam⟩ := (H s').hpoly.pos
    let ι : ZMod n ⊕ ZMod m ⊕ κ → U := fun | .inl t => .v t | .inr (.inl c) => .u c | .inr (.inr k) => .cap k
    have ιx : ∀ v, X s' (ι v) = (PT4.Cls.gvec n m (f s') gg (E s') v, 0) := by rintro (t | c | k) <;> rfl
    refine FL s' Ψ (fun v => (l (ι v))⁻¹) (fun v => (Mq.map fun x : ℚ => (x : ℝ)) *ᵥ z (ι v)) (fun v => ⟨inv_pos.2 (l0 _), ?_⟩) (dv (lam.comp (LinearMap.inl ℝ F5 (Fin r → ℝ)))) (fun v => ?_) Lf fun v a => ?_
    · have e : (θ.symm.trans Φ) (x s' (ι v)) = F (PT4.Cls.gvec n m (f s') gg (E s') v) := by
        show Φ (θ.symm (θ (X s' (ι v)))) = Φ (_, 0)
        rw [LinearEquiv.symm_apply_apply, ιx]; rfl
      rw [(hz2 (ι v)).2, Matrix.mulVec_smul, e]; rfl
    · rw [dv_dot]
      have := hlam (ι v)
      rw [show XX d A q (g s') n m (f s') gg (E s') ok (ι v) = _ from ιx v] at this
      exact this
    · show ∑ i, ((Mq a i : ℚ) : ℝ) * z (ι v) i ∈ Lf
      exact sum_mem fun i _ => mul_mem (SubfieldClass.ratCast_mem Lf _) (hLf _ i)

/-- the change of E keeps the clause: h_y and p_(y,e) at the moved vectors are positive multiples of the old values -/
theorem FServedO.gl {r : ℕ} {s : Type} {E H : Finset (MvPolynomial s ℚ)} {I : Type} [Fintype I] {h h' : Basic E H → EV (r + 5)} {p p' : Basic E H → I → EV (r + 5)} (D : FServedO E H h' p')
    {M : Basic E H → Matrix (Fin (r + 5)) (Fin (r + 5)) ℝ} (Md : ∀ y, (M y).det ≠ 0) (Mr : ∀ i j, Reg E H fun y => M y i j) (a : Basic E H → ℝ) (b : Basic E H → I → ℝ) (a0 : ∀ j, 0 < a j) (b0 : ∀ j e, 0 < b j e)
    (hh : ∀ j y, h j ⬝ᵥ y = a j * (h' j ⬝ᵥ (M j *ᵥ y))) (hp : ∀ j e y, p j e ⬝ᵥ y = b j e * (p' j e ⬝ᵥ (M j *ᵥ y))) : FServedO E H h p := by
  obtain ⟨KU, _, D, Γ, Dok, ⟨r1, r2⟩, k⟩ := D
  have dotr : ∀ (x : Basic E H → EV (r + 5)) (_ : ∀ a, Reg E H fun y => x y a) i, Reg E H fun y => (eqm (Md y)).symm (x y) i := fun x hx i => by
    show Reg E H fun y => iv (M y) i ⬝ᵥ x y
    exact Reg.dot (Reg.iv Mr Md i) hx
  refine ⟨KU, inferInstance, D, fun y => (Γ y).trans (eqm (Md y)).symm, Dok, ⟨fun i a => dotr _ (r1 i) a, fun j a => dotr _ (r2 j) a⟩, fun N1 M1 h1 h2 => ?_⟩
  obtain ⟨fU, big, own, rg, S, fS, f, Z, k1, k2, k3, k4, k5⟩ := k N1 M1 h1 h2
  obtain ⟨f', g1, g2, g3⟩ := gl_core k1 k2 k3 (fun j => eqm (Md j)) a b a0 b0 hh hp
  have mv : ∀ y u, M y *ᵥ (eqm (Md y)).symm (Γ y (D.lst N1 M1 y u)) = Γ y (D.lst N1 M1 y u) := fun y u => LinearEquiv.apply_symm_apply (eqm (Md y)) _
  refine ⟨fU, big, fun y u h => own y u ?_, fun u a => dotr _ (rg u) a, S, fS, f', Z, g1, g2, g3, k4, fun w t ht => ?_⟩
  · rcases h with h | ⟨e, h⟩
    · rw [LinearEquiv.trans_apply, hh, mv] at h
      exact Or.inl ((mul_eq_zero.1 h).resolve_left (a0 y).ne')
    · rw [LinearEquiv.trans_apply, hp, mv] at h
      exact Or.inr ⟨e, (mul_eq_zero.1 h).resolve_left (b0 y e).ne'⟩
  obtain ⟨y, Ψ, c, hc, hy⟩ := k5 w t ht
  exact ⟨y, (eqm (Md y)).trans Ψ, c, fun u => ⟨(hc u).1, by rw [LinearEquiv.trans_apply]; show _ = c u • Ψ (eqm (Md y) ((eqm (Md y)).symm _)); rw [LinearEquiv.apply_symm_apply]; exact (hc u).2⟩, hy⟩

/-- THE HOST THEOREM WITH GOOD STARS IN THE STRONG SENSE AND THE CLAUSE ON THE UPPER CAPS.
HAND PROOF. That of `families_host_strong` with the last two theorems. FIDELITY. `families_host_strong` with one more clause in the conclusion; no hypothesis is added. -/
theorem families_host_own (r : ℕ) : FamHostO r := by
  classical
  intro I _ h0 p0 c hc hs
  have hs : PT4.Dm.Star h0 (thn h0 c p0) := hs
  -- a rational form h1
  obtain ⟨i, hi⟩ : ∃ i, h0 i ≠ 0 := by
    by_contra k; push Not at k
    obtain ⟨u, hu, -⟩ := hs.up
    rw [show h0 = 0 from funext k, zero_dotProduct] at hu; exact lt_irrefl _ hu
  obtain ⟨u0, hu0⟩ : ∃ u0 : EV (r + 5), u0 = Pi.single i 1 := ⟨_, rfl⟩
  have du : ∀ v : EV (r + 5), v ⬝ᵥ u0 = v i := fun v => by rw [hu0, dotProduct_single, mul_one]
  obtain ⟨h1, hh1⟩ : ∃ h1 : EV (r + 5), h1 = Pi.single i 1 := ⟨_, rfl⟩
  have h1i : h1 i = 1 := by rw [hh1, Pi.single_eq_same]
  have hu : h1 ⬝ᵥ u0 = 1 := by rw [du, h1i]
  have r1 : ∀ a, IsRat (h1 a) := fun a => by
    rw [hh1]; by_cases k : a = i
    · rw [k, Pi.single_eq_same]; exact ⟨1, by simp⟩
    · rw [Pi.single_eq_of_ne k]; exact ⟨0, by simp⟩
  have ru : ∀ a, IsRat (u0 a) := fun a => by rw [hu0, ← hh1]; exact r1 a
  -- the bijection b and its inverse
  let b : (I → EV (r + 5)) → I → EV (r + 5) := fun p => back h1 u0 h0 p
  let b' : (I → EV (r + 5)) → I → EV (r + 5) := fun p e => p e - p e i • (h1 - h0)
  have bv : ∀ p e, b p e = p e - (p e i / h0 i) • (h0 - h1) := fun p e => by show p e - _ • _ = _; rw [du, du]
  have cb : Continuous b := continuous_pi fun e => by
    simp only [bv]
    have ci : Continuous fun p : I → EV (r + 5) => p e i := (continuous_apply i).comp (continuous_apply e)
    have c2 : Continuous fun p : I → EV (r + 5) => (p e i / h0 i) • (h0 - h1) := (ci.div_const _).smul continuous_const
    exact (continuous_apply e).sub c2
  have cb' : Continuous b' := continuous_pi fun e => by
    have ci : Continuous fun p : I → EV (r + 5) => p e i := (continuous_apply i).comp (continuous_apply e)
    have c2 : Continuous fun p : I → EV (r + 5) => p e i • (h1 - h0) := ci.smul continuous_const
    exact (continuous_apply e).sub c2
  have bb' : ∀ p, b (b' p) = p := fun p => funext fun e => by
    rw [bv]
    have : b' p e i = p e i * h0 i := by show p e i - p e i * (h1 i - h0 i) = _; rw [h1i]; ring
    rw [this, mul_div_cancel_right₀ _ hi]
    show p e - p e i • (h1 - h0) - p e i • (h0 - h1) = _
    rw [← neg_sub h0 h1, smul_neg]; abel
  have b'b : ∀ p, b' (b p) = p := fun p => funext fun e => by
    show b p e - b p e i • (h1 - h0) = _
    have : b p e i = p e i / h0 i := by
      rw [bv]; show p e i - p e i / h0 i * (h0 i - h1 i) = _; rw [h1i]; field_simp; ring
    rw [this, bv, ← neg_sub h0 h1, smul_neg]; abel
  let c' : (I → EV (r + 5)) → I → ℝ := fun p => c (b' p)
  have bt : ∀ p, b (thn h0 c p) = thn h1 c' (b p) := fun p => funext fun e => by
    show b (thn h0 c p) e = b p e + c (b' (b p)) e • h1
    rw [b'b, bv, bv]
    show p e + c p e • h0 - ((p e i + c p e * h0 i) / h0 i) • (h0 - h1) = _
    rw [add_div, mul_div_cancel_right₀ _ hi, add_smul, smul_sub (c p e)]; abel
  have st : ∀ (h : EV (r + 5)) (_ : h ⬝ᵥ u0 ≠ 0) (p : I → EV (r + 5)), PT4.Dm.Star h p ↔ PT4.Dm.Star h1 (back h1 u0 h p) := fun h hh p => by
    obtain ⟨T, t1, t2⟩ := back_iso hu h hh p
    exact ⟨fun S => star_gl S T.symm (fun y => by rw [t1, LinearEquiv.apply_symm_apply]) fun e y => by rw [t2, LinearEquiv.apply_symm_apply], fun S => star_gl S T t1 t2⟩
  have h0u : h0 ⬝ᵥ u0 ≠ 0 := by rw [du]; exact hi
  have hs1 : PT4.Dm.Star h1 (thn h1 c' (b p0)) := by rw [← bt]; exact (st h0 h0u _).1 hs
  -- vertices, frame, numbers
  obtain ⟨V, _, inc, w, wmod, wc, wr, i1, i2, i3, ev⟩ := starVertR (n := r + 3) (by omega) I h1 (thn h1 c' (b p0)) hs1
  have wc : Continuous w := continuous_pi wc
  have hI : Inc inc := ⟨i1, fun f => by
    obtain ⟨a, ai, ha⟩ := i2 f
    exact ⟨a ⟨0, by omega⟩, a ⟨1, by omega⟩, fun e => by have := congrArg Fin.val (ai e); simp at this, (ha _).2 ⟨_, rfl⟩, (ha _).2 ⟨_, rfl⟩⟩, i3⟩
  have ev : ∀ᶠ P in 𝓝 (thn h1 c' (b p0)), PT4.Dm.Star h1 P ∧ Verts h1 P (w P) inc := ev.mono fun P H => ⟨H.1, ⟨fun f => (H.2.1 f).1, fun f => (H.2.1 f).2.1, fun e f => (H.2.1 f).2.2 e, H.2.2⟩⟩
  obtain ⟨J, _, θr, d, q, W, Δ, G0, ⟨sq, d12⟩, Pn, W1, hinr, ocr⟩ := winFacts12 r I V h1 (thn h1 c' (b p0)) (w (thn h1 c' (b p0))) inc hs1 ev.self_of_nhds.2 hI
  obtain ⟨θ, Rθ, hin, oc⟩ := rat_frame hinr ocr
  obtain ⟨nb0, nb, B, A0, A, Pr0, Pr, eka, eρ, ehh, eM⟩ := parP r J d Pn.sep Pn.s01 W Δ W1
  have hc' : ∀ᶠ P in 𝓝 (b p0), ContinuousAt c' P := by
    have t : Tendsto b' (𝓝 (b p0)) (𝓝 p0) := by have := cb'.tendsto (b p0); rwa [b'b] at this
    exact (t.eventually hc).mono fun P H => H.comp cb'.continuousAt
  rw [mem_closure_iff]
  intro N oN xN
  obtain ⟨Q1, n1, G, aG, hG⟩ := oneWin r I V J θ h1 d q W Δ B nb A Pn Pr hin inc hI w (fun P δ => funext fun f => wmod P δ f) wc c' (b p0) hc' ev G0 oc (b' ⁻¹' N) (oN.preimage cb') (by show b' (b p0) ∈ N; rw [b'b]; exact xN)
  refine ⟨b' Q1, n1, mem_interior_iff_mem_nhds.2 ?_⟩
  have tb : Tendsto b (𝓝 (b' Q1)) (𝓝 Q1) := by have := cb.tendsto (b' Q1); rwa [bb'] at this
  refine (tb.eventually hG).mono fun p' hP => ?_
  show FGoodStarO h0 (thn h0 c p')
  rw [← bt] at hP
  -- one box
  have near : ∀ᶠ x : EV (r + 5) × (I → EV (r + 5)) in 𝓝 (h0, thn h0 c p'), x.1 ⬝ᵥ u0 ≠ 0 ∧ ((PT4.Dm.Star h1 (back h1 u0 x.1 x.2) ∧ Verts h1 (back h1 u0 x.1 x.2) (w (back h1 u0 x.1 x.2)) inc) ∧ OC θ h1 d q W Δ (w (back h1 u0 x.1 x.2)) (back h1 u0 x.1 x.2) G ∧
      SameL (wl d q A (cf θ (w (back h1 u0 x.1 x.2)) (back h1 u0 x.1 x.2) G)) (wl d q A (cf θ (w (b (thn h0 c p'))) (b (thn h0 c p')) G))) := by
    have cB : ContinuousAt (fun x : EV (r + 5) × (I → EV (r + 5)) => back h1 u0 x.1 x.2) (h0, thn h0 c p') := by
      refine continuousAt_pi.2 fun e => ?_
      have c1 : ContinuousAt (fun x : EV (r + 5) × (I → EV (r + 5)) => x.2 e) (h0, thn h0 c p') := ((continuous_apply e).comp continuous_snd).continuousAt
      have c2 : ContinuousAt (fun x : EV (r + 5) × (I → EV (r + 5)) => x.1) (h0, thn h0 c p') := continuousAt_fst
      exact c1.sub (((dot_at c1 continuousAt_const).div (dot_at c2 continuousAt_const) h0u).smul (c2.sub continuousAt_const))
    have c0 : ContinuousAt (fun x : EV (r + 5) × (I → EV (r + 5)) => x.1 ⬝ᵥ u0) (h0, thn h0 c p') := dot_at continuousAt_fst continuousAt_const
    exact (c0.eventually_ne h0u).and (cB.tendsto.eventually hP)
  obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff.1 near
  refine ⟨(st h0 h0u _).2 hP.self_of_nhds.1.1, ε, ε0, fun s _ E H hne h p rh rp nh np => ?_⟩
  have K := fun y => hε (y := (h y, p y)) (by
    rw [Prod.dist_eq]
    exact max_lt ((dist_pi_lt_iff ε0).2 fun a => nh y a) ((dist_pi_lt_iff ε0).2 fun e => (dist_pi_lt_iff ε0).2 fun a => np y e a))
  have rc : ∀ {x : ℝ}, IsRat x → Reg E H fun _ => x := fun h => PT4.Fm.reg_rat h
  have rP : ∀ e a, Reg E H fun y => back h1 u0 (h y) (p y) e a := fun e a =>
    (rp e a).sub (((Reg.dot (g := fun _ => u0) (fun a => rp e a) fun a => rc (ru a)).div (Reg.dot (g := fun _ => u0) rh fun a => rc (ru a)) fun y => (K y).1).mul ((rh a).sub (rc (r1 a))))
  have S := hostO θ h1 d q W Δ B nb0 nb A0 A Rθ Pn sq d12 Pr0 Pr eka eρ ehh eM hin inc hI E H hne (fun y => w (back h1 u0 (h y) (p y))) (fun y => back h1 u0 (h y) (p y)) (fun _ => G) (wr r1 s E H _ rP) rP (fun e a => rc (aG e a))
    (fun y => (K y).2.1.1) (fun y => (K y).2.1.2) (fun y => (K y).2.2.1) fun y y' => (K y).2.2.2.trans (K y').2.2.2.symm
  have M := fun y => back_mat hu (h y) (K y).1 (p y)
  refine S.gl (M := fun y => 1 + Matrix.vecMulVec u0 (h y - h1)) (fun y => (M y).1) (fun a a' => ?_) (fun _ => 1) (fun _ _ => 1) (fun _ => _root_.one_pos) (fun _ _ => _root_.one_pos) (fun y z => by rw [one_mul]; exact (M y).2.1 z) fun y e z => by rw [one_mul]; exact (M y).2.2 e z
  show Reg E H fun y => (1 : Matrix (Fin (r + 5)) (Fin (r + 5)) ℝ) a a' + u0 a * (h y a' - h1 a')
  refine Reg.add ?_ ((rc (ru a)).mul ((rh a').sub (rc (r1 a'))))
  rw [Matrix.one_apply]; split_ifs; exacts [Reg.one, Reg.zero]

end PT4.Fdm.W.Big
