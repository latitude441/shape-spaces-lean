/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetFamilyDim.Box
public import Library.FacetFamilyDim.Lock
public import Library.FacetFamilyDim.Serve
public import Library.FacetFamilyDim.Defs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Let y -> P y be a family of stars with one form h0, regular over Q on a non-empty basic set S, with regular vertices, regular further vectors, the strict conditions in a rational frame and ONE window lattice. Then for each N the family is served: `FServedR`.

THE HOST FOR A FAMILY OVER A BASIC SET S: `hostFam`.
The whole list of `boxesR` in the frame theta gives the polytopes; `served_ofS` gives the clauses for the members. Regular: the vectors in the frame are regular and theta is rational. Fields: let z u = c u Psi(x y u) have all coordinates in L. A rational 5 x (r+5) matrix M is injective on the 5-space that Psi theta makes of the base vectors (such M are dense, `rat_proj`); so M z is a multiple of a linear image in R^5 of the base vectors, with coordinates in L, and the field clause of the base gives y over L.

Notes on the statements. S is any non-empty basic set; h0 may be real. The one lattice is a hypothesis (it comes from part 10, `oneWin`). No cited theorem.

=== STATEMENTS
* hostFam : Here d = r + 4 and the vectors are in R^(r+5), for any r >= 0. A regular family of stars with one form h0 over a non-empty basic set, with regular vertices, the strict conditions in a rational frame and one window lattice, is served for each N (`hostFam`).
* to_served : The clauses of `served_ofS` with regular vectors give `FServedR`
* rat_proj : a rational linear map that is injective on a given image of R^5
-/

/-! # Facet family dim: host

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.Ari

namespace PT4.Fdm.W

open PT4.Dm PT4.Dm.W PT4.Fdm PT4.Cls

open PT4.Dim (F5 FF Ix Base)

open PT4.Arith (Ell)

open PT4.Fp PT4.Fa

open PT4.Fm (IsRat)

/-- the frame and its inverse have rational coefficients -/
structure RatIso {r : ℕ} (θ : FF r ≃ₗ[ℝ] EV (r + 5)) : Prop where
  e : ∀ i a, IsRat (θ (cE r i) a)
  s : ∀ j a, IsRat (θ (PT4.Dim.pp j) a)
  e' : ∀ i m, IsRat ((θ.symm (Pi.single i 1)).1 m)
  s' : ∀ i j, IsRat ((θ.symm (Pi.single i 1)).2 j)

theorem coord_sum {n : ℕ} (φ : EV n →ₗ[ℝ] ℝ) (v : EV n) : φ v = ∑ i, v i * φ (Pi.single i 1) := by
  rw [LinearMap.pi_apply_eq_sum_univ φ v]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (fun j => if i = j then (1 : ℝ) else 0) = Pi.single i 1 := funext fun j => by rw [Pi.single_apply]; simp only [eq_comm]
  rw [this, smul_eq_mul]

section

variable {T : Type} {Es Hs : Finset (MvPolynomial T ℚ)} {r : ℕ} {θ : FF r ≃ₗ[ℝ] EV (r + 5)}

theorem RatIso.fwd (R : RatIso θ) {w : Basic Es Hs → FF r} (h1 : ∀ m, Reg Es Hs fun y => (w y).1 m) (h2 : ∀ j, Reg Es Hs fun y => (w y).2 j) (a : Fin (r + 5)) : Reg Es Hs fun y => θ (w y) a := by
  have e : ∀ y, θ (w y) a = ∑ i, (w y).1 i * θ (cE r i) a + ∑ j, (w y).2 j * θ (PT4.Dim.pp j) a := fun y => dual_all ((LinearMap.proj a).comp θ.toLinearMap) (w y)
  simp only [e]
  exact (Reg.sum _ fun i => (h1 i).mul (PT4.Fm.reg_rat (R.e i a))).add (Reg.sum _ fun j => (h2 j).mul (PT4.Fm.reg_rat (R.s j a)))

theorem RatIso.bwd (R : RatIso θ) {v : Basic Es Hs → EV (r + 5)} (h : ∀ a, Reg Es Hs fun y => v y a) : (∀ m, Reg Es Hs fun y => (θ.symm (v y)).1 m) ∧ ∀ j, Reg Es Hs fun y => (θ.symm (v y)).2 j := by
  constructor
  · intro m
    have e : ∀ y, (θ.symm (v y)).1 m = ∑ i, v y i * (θ.symm (Pi.single i 1)).1 m := fun y => coord_sum (((LinearMap.proj m).comp (LinearMap.fst ℝ F5 (Fin r → ℝ))).comp θ.symm.toLinearMap) (v y)
    simp only [e]
    exact Reg.sum _ fun i => (h i).mul (PT4.Fm.reg_rat (R.e' i m))
  · intro j
    have e : ∀ y, (θ.symm (v y)).2 j = ∑ i, v y i * (θ.symm (Pi.single i 1)).2 j := fun y => coord_sum (((LinearMap.proj j).comp (LinearMap.snd ℝ F5 (Fin r → ℝ))).comp θ.symm.toLinearMap) (v y)
    simp only [e]
    exact Reg.sum _ fun i => (h i).mul (PT4.Fm.reg_rat (R.s' i j))

end

/-- the clauses of `served_ofS` with regular vectors give `FServedR` -/
theorem to_served {T : Type} [Fintype T] {Es Hs : Finset (MvPolynomial T ℚ)} {N μ : ℕ} {I U : Type} [Fintype I] [Fintype U] {h : Basic Es Hs → EV μ} {p : Basic Es Hs → I → EV μ} {x : Basic Es Hs → U → EV μ} (big : N ≤ Fintype.card U) (rg : ∀ u a, Reg Es Hs fun y => x y u a)
    (SV : ∃ (S : Type) (_ : Fintype S) (f : Basic Es Hs → S → EV μ) (Z : Option I ⊕ S → U → Prop), (∀ y, PT4.Dm.Pol (x y) (PT4.Dm.fct (h y) (p y) (f y))) ∧ (∀ y g u, PT4.Dm.fct (h y) (p y) (f y) g ⬝ᵥ x y u = 0 ↔ Z g u) ∧
      (∀ y z, h y ⬝ᵥ z = 0 → (∀ e, 0 ≤ p y e ⬝ᵥ z) → ∀ σ, 0 ≤ f y σ ⬝ᵥ z) ∧ (∀ u u', Z (.inl none) u → (∀ e, Z (.inl (some e)) u → Z (.inl (some e)) u') → u' = u) ∧
      ∀ (w : U → EV μ) (t : S → EV μ), (∀ σ u, 0 ≤ t σ ⬝ᵥ w u ∧ (t σ ⬝ᵥ w u = 0 ↔ Z (.inr σ) u)) →
        ∃ (y : Basic Es Hs) (Ψ : EV μ ≃ₗ[ℝ] EV μ) (c : U → ℝ), (∀ u, 0 < c u ∧ w u = c u • Ψ (x y u)) ∧ ∀ L : Subfield ℝ, (∀ u a, w u a ∈ L) → ∀ i, y.1 i ∈ L) : FServedR Es Hs N h p := by
  obtain ⟨S, fS, f', Z, k1, k2, k3, k4, k5⟩ := SV
  exact ⟨U, S, inferInstance, fS, x, f', Z, big, k1, k2, k3, k4, fun u => ⟨fun _ => 1, fun _ => _root_.one_pos, fun a => by simp only [one_mul]; exact rg u a⟩, k5⟩

/-- a rational linear map that is injective on a given image of R^5 -/
theorem rat_proj {μ : ℕ} (F : F5 →ₗ[ℝ] EV μ) (hF : Function.Injective F) : ∃ M : Matrix (Fin 5) (Fin μ) ℚ, Function.Injective fun e : F5 => (M.map (fun x : ℚ => (x : ℝ))) *ᵥ F e := by
  obtain ⟨g, hg⟩ := F.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hF)
  let Q : Matrix (Fin μ) (Fin 5) ℝ := LinearMap.toMatrix' F
  have hQ : ∀ e, Q *ᵥ e = F e := fun e => LinearMap.toMatrix'_mulVec F e
  have o : IsOpen {M : Matrix (Fin 5) (Fin μ) ℝ | (M * Q).det ≠ 0} := isOpen_ne.preimage (Continuous.matrix_det (continuous_id.matrix_mul continuous_const))
  have h1 : (LinearMap.toMatrix' g * Q).det ≠ 0 := by
    rw [← LinearMap.toMatrix'_comp, hg, LinearMap.toMatrix'_id, Matrix.det_one]; exact one_ne_zero
  have dn : DenseRange fun M : Fin 5 → Fin μ → ℚ => (fun i j => (M i j : ℝ) : Fin 5 → Fin μ → ℝ) := DenseRange.piMap fun _ => DenseRange.piMap fun _ => Rat.denseRange_cast
  obtain ⟨M, hM⟩ := dn.exists_mem_open (s := {M : Matrix (Fin 5) (Fin μ) ℝ | (M * Q).det ≠ 0}) o ⟨_, h1⟩
  refine ⟨M, fun e e' h => ?_⟩
  have h' : (Matrix.of fun i j => (M i j : ℝ)) *ᵥ (Q *ᵥ e) = (Matrix.of fun i j => (M i j : ℝ)) *ᵥ (Q *ᵥ e') := by rw [hQ, hQ]; exact h
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at h'
  exact Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hM)) h'

theorem hostFam {r : ℕ} {I V J : Type} [Fintype I] [Fintype V] [Fintype J] (θ : FF r ≃ₗ[ℝ] EV (r + 5)) (h0 : EV (r + 5)) (d : Pd r J) (q : J → V ⊕ I) (W Δ B nb : ℕ) (A : Dat r J nb)
    (Rθ : RatIso θ) (Pn : Pins d q) (sq : ∀ j l, IsRat (d.s j l)) (Pr : Par d A W Δ B) (h00 : InnP W (-pf θ h0)) (inc : V → I → Prop) (hI : Inc inc)
    {T : Type} [Fintype T] (Es Hs : Finset (MvPolynomial T ℚ)) (hne : (Basic Es Hs).Nonempty) (N : ℕ) (y : Basic Es Hs → V → EV (r + 5)) (P G : Basic Es Hs → I → EV (r + 5))
    (ry : ∀ f a, Reg Es Hs fun s => y s f a) (rP : ∀ e a, Reg Es Hs fun s => P s e a) (rG : ∀ e a, Reg Es Hs fun s => G s e a)
    (hS : ∀ s, Star h0 (P s)) (hV : ∀ s, Verts h0 (P s) (y s) inc) (hO : ∀ s, OC θ h0 d q W Δ (y s) (P s) (G s))
    (lat : ∀ s s', SameL (wl d q A (cf θ (y s) (P s) (G s))) (wl d q A (cf θ (y s') (P s') (G s')))) : FServedR Es Hs N (fun _ => h0) P := by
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
  obtain ⟨n, m, κ, _, f, gg, E, ok, a0, c0, xc, nN, M, H, L, RX, FL⟩ := boxesR Es Hs hne Pr Pn sq N g (fun c => (Rθ.bwd (aC c)).1) (fun c => (Rθ.bwd (aC c)).2) (fun s => (hO s).ht) (fun s => (hO s).bd) (fun s => (hO s).pin) lat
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
  have big : N ≤ Fintype.card U := by
    have : NeZero n := ⟨by omega⟩
    have e : Fintype.card (ZMod n) ≤ Fintype.card U := Fintype.card_le_of_injective (fun t => (Ix.v t : U)) fun a b h => Ix.v.inj h
    rw [ZMod.card] at e; omega
  refine to_served big (fun u a => Rθ.fwd (RX u).1 (RX u).2 a) (served_ofS s0 (ov := fun y L => ∀ i, y.1 i ∈ L) x {u | ¬ IsC u} Z0 Ze hx (fun s s' φ hφ => ?_) hh hE0 pp hE1 (fun e e' h => ?_) (fun e h => ?_) ?_ ?_ ?_ (fun s z hz hz' => ?_) (fun s z hz => ?_))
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

end PT4.Fdm.W
