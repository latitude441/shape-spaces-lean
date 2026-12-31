/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetEveryDimension.BaseDefs
public import Library.FacetKAllDim.Base

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
THE BASE FAMILY OF A HOST WHOSE COLUMNS MOVE. `Pre`: the fields of `MovFam` that do not speak of the window. `Host.pre`: each host with a core (columns move with the class y) and further caps D (ghost caps) gives such a family: the vectors are the sides and the caps of the core, WITHOUT D; the cells of ok are the cells that are valid for the core AND for D. `Pre.tr`: an affine change of the columns and rows keeps `Pre`.
(1) The caps of the core and D are one weak system (`Host.sysJ`), so the base facts (B2) hold (`cgood`). (3) Two classes have different columns (`Host.dist`), and a linear map that takes the sides of one to multiples of the sides of the other fixes the columns 0..4, so all columns (`col_core`). (4) Affine change: the linear map `th` of R^5 takes the vectors to positive multiples of the new vectors, the factor does not depend on the class.

Notes on the statements. No cited theorem.

=== STATEMENTS
* Host_pre, tr : Each host with a core whose columns move with the class gives a family of bases (`Host_pre`), and an affine change of the columns and rows keeps this (`Pre.tr`).
* rigE : The valid cells and the caps of the core alone force the columns to be those of one class
* good_tr : a base whose vectors are, up to factors, the images under a linear map that keeps the constant function 1
-/

/-! # Facet every dimension: base host

An extract: this file holds only a part of the declarations of a larger file. -/

open PT4.Red hiding val aff

open Module PT4.Arith PT4.Per

open PT4.Cls (VV EE gv gvec okc Incc Same Grid T_A T_B T_C PG sv col_core okc_same rim_okc row_c Inc1)

open PT4.Dim (Base F5)

open PT4.Dim.K (GoodK bv cbase cgood crig cvec_ne sysJ_sub)

open PT4.Fb (Host mv mv_pt th thl T_sy T_th' Etr Etr_F Etr_vec gv_A)

namespace PT4.Dm

/-- the fields of `MovFam` without the window -/
structure Pre {S κ : Type} (n m : ℕ) (f : S → ℕ → ℝ) (g : ℕ → ℝ) (E : S → κ → Ell) (ok : ZMod n → ZMod m → Prop) : Prop where
  grid : ∀ s, Grid n m (f s) g (E s)
  same : ∀ s s', Same n m (f s) g (f s') g (E s) (E s')
  good : ∀ s, GoodK (gbase n m (f s) g (E s) ok)
  dist : ∀ s, (gbase n m (f s) g (E s) ok).Dist
  rig : ∀ s (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V], finrank ℝ V = 5 → ∀ (y : ZMod n ⊕ ZMod m ⊕ κ → V) (F : ZMod n → ZMod m → Dual ℝ V),
    (∀ t c, ok t c → ∀ i, 0 ≤ F t c (y i) ∧ (F t c (y i) = 0 ↔ (gbase n m (f s) g (E s) ok).A t c (bv (gbase n m (f s) g (E s) ok) i) = 0)) →
      ∃ s', ∃ Ψ : F5 ≃ₗ[ℝ] V, ∀ t c, ok t c → ∃ k : ℝ, 0 < k ∧ ∀ e, F t c (Ψ e) = k * (gbase n m (f s') g (E s') ok).A t c e
  ne : ∀ s s', s ≠ s' → ∀ (Φ : F5 →ₗ[ℝ] F5) (l : ZMod n ⊕ ZMod m ⊕ κ → ℝ), (∀ i, 0 < l i) → ¬ ∀ i, Φ (bv (gbase n m (f s) g (E s) ok) i) = l i • bv (gbase n m (f s') g (E s') ok) i

theorem bv_gbase {κ : Type} (n m : ℕ) (f g : ℕ → ℝ) (E : κ → Ell) (ok : ZMod n → ZMod m → Prop) (i) : bv (gbase n m f g E ok) i = gvec n m f g E i := by
  rcases i with i | i | i <;> rfl

theorem gA {κ : Type} (n m : ℕ) (f g : ℕ → ℝ) (E : κ → Ell) (ok : ZMod n → ZMod m → Prop) (t c) (e : F5) : (gbase n m f g E ok).A t c e = T (pt (f t.val)) (pt (g c.val)) e := rfl

section

variable {Λ Y ι β O J : Type} [Fintype Λ] {N1 M1 : ℕ} {pl : Λ → ℕ} {ξ : Y → Λ → ℝ} {C : Y → ι → Ell} {nb mb t0 r0 : ℕ} {fb : Y → ℕ → ℝ} {D : Y → β → Ell} {W : Y → O → Ell} {P Q : Y → J → ℝ × ℝ}
  {zD : J → β → Prop} {zO : J → O → Prop} {zA : J → ℕ → Prop}

/-- the valid cells and the caps of the core alone force the columns to be those of one class -/
theorem rigE (H : Host N1 M1 pl ξ C nb mb t0 r0 fb D W P Q zD zO zA) : ∀ (y : Y) (a : ZMod (N1 + Fintype.card Λ + 100 + 1) → ℝ × ℝ), PT4.Red.Poly a → (∀ t, ∀ k : ℕ, col N1 (XF (ξ y)) t.val = k → a t = PT4.Arith.pt (k : ℝ)) →
    (∀ i : ι, ∃ f g : Fin 3 → ℝ, ∀ t r, okc N1 M1 (Fintype.card Λ) (XF (ξ y)) (Sum.elim (C y) (D y)) t r → 0 ≤ PT4.Arith.aff f (a t) + PT4.Arith.aff g (PT4.Arith.pt (r.val : ℝ)) ∧
      (PT4.Arith.aff f (a t) + PT4.Arith.aff g (PT4.Arith.pt (r.val : ℝ)) = 0 ↔ (C y i).F (col N1 (XF (ξ y)) t.val) (r.val : ℝ) = 0)) →
    ∃ y', ∀ t, a t = PT4.Arith.pt (col N1 (XF (ξ y')) t.val) := by
  intro y a pa ha hc
  have h := H.K
  have hX := h.nm.card y
  have S0 := h.sys y
  have hg := h.nm.good y
  have n := h.nm.nn_eq y
  have val : ∀ t : ℕ, t < N1 + Fintype.card Λ + 100 + 1 → ((t : ℕ) : ZMod (N1 + Fintype.card Λ + 100 + 1)).val = t := fun t ht => ZMod.val_cast_of_lt ht
  have rval : ∀ z : ℕ, z < mm M1 → ((z : ℕ) : ZMod (mm M1)).val = z := fun z hz => ZMod.val_cast_of_lt hz
  have idx : ∀ τ : ℕ ⊕ Λ, ∃ t : ZMod (N1 + Fintype.card Λ + 100 + 1), In N1 τ → col N1 (XF (ξ y)) t.val = cv (ξ y) τ := by
    intro τ
    by_cases q : In N1 τ
    · obtain ⟨t, h1, h2⟩ := h.nm.col_of y q
      exact ⟨(t : ZMod _), fun _ => by rw [val t h1]; exact h2⟩
    · exact ⟨0, fun k => absurd k q⟩
  choose J hJ using idx
  have Ju : ∀ (t : ZMod (N1 + Fintype.card Λ + 100 + 1)) (τ : ℕ ⊕ Λ), In N1 τ → col N1 (XF (ξ y)) t.val = cv (ξ y) τ → t = J τ := by
    intro t τ h1 h2
    apply ZMod.val_injective
    exact col_inj hg (by rw [n]; exact ZMod.val_lt t) (by rw [n]; exact ZMod.val_lt _) (by rw [h2, hJ τ h1])
  have Jl : ∀ s t, In N1 s → In N1 t → (cv (ξ y) s < cv (ξ y) t ↔ (J s).val < (J t).val) := by
    intro s t h1 h2
    rw [← hJ s h1, ← hJ t h2]
    exact col_lt_iff hg (by rw [n]; exact ZMod.val_lt _) (by rw [n]; exact ZMod.val_lt _)
  have rimc : ∀ i τ, ∀ z : ℕ, (C y i).F (cv (ξ y) τ) z = 0 → In N1 τ ∧ z < M1 := by
    intro i τ z e
    constructor
    · rcases τ with m | b
      · show m ≤ N1 + 100
        by_contra k
        have := S0.I1 i (m : ℝ) z (Or.inl (by exact_mod_cast (by omega : N1 ≤ m)))
        rw [show cv (ξ y) (.inl m) = (m : ℝ) from rfl] at e
        rw [e] at this; exact lt_irrefl _ this
      · trivial
    · by_contra k
      have := S0.I1 i (cv (ξ y) τ) z (Or.inr (by exact_mod_cast (not_lt.1 k)))
      rw [e] at this; exact lt_irrefl _ this
  suffices Q : ∃ y', ∀ b, (Sum.elim (fun m : ℕ => if m ≤ N1 + 100 then a (J (.inl m)) else pt (m : ℝ)) (fun b => a (J (.inr b))) : ℕ ⊕ Λ → ℝ × ℝ) (.inr b) = pt (ξ y' b) by
    obtain ⟨y', hy'⟩ := Q
    refine ⟨y', fun t => ?_⟩
    obtain ⟨τ, i, e1, e2⟩ := h.nm.col_tau y y' (ZMod.val_lt t)
    rw [e2, Ju t τ i e1]
    rcases τ with m | b
    · exact ha _ m (hJ _ i)
    · exact hy' b
  refine h.rigid y _ ?_ ?_ ?_
  · intro m hm
    show (if m ≤ N1 + 100 then a (J (.inl m)) else pt (m : ℝ)) = _
    rw [ite_eq_left hm]
    exact ha _ m (hJ _ hm)
  · -- the order
    have eB : ∀ τ, In N1 τ → (Sum.elim (fun m : ℕ => if m ≤ N1 + 100 then a (J (.inl m)) else pt (m : ℝ)) (fun b => a (J (.inr b))) τ) = a (J τ) := by
      intro τ i
      rcases τ with m | b
      · show (if m ≤ N1 + 100 then a (J (.inl m)) else pt (m : ℝ)) = _
        exact ite_eq_left i
      · rfl
    rintro s t ⟨h1, h2, h3, h4⟩
    have q := (Jl s t h1 h2).1 h3
    have b3 := ZMod.val_lt (J t)
    have vs : (J s + 1).val = (J s).val + 1 := by rw [puValSucc (by omega), ite_eq_left (by omega)]
    have succ : J t = J s + 1 := by
      apply ZMod.val_injective
      rw [vs]
      by_contra k
      obtain ⟨σ, i, e⟩ := h.nm.col_name y (ZMod.val_lt (J s + 1))
      have e3 := Ju _ σ i e
      refine h4 σ i ⟨(Jl s σ h1 i).2 ?_, (Jl σ t i h2).2 ?_⟩
      · rw [← e3, vs]; omega
      · rw [← e3, vs]; omega
    obtain ⟨u, v, w, hh⟩ := pa (J s)
    refine ⟨u, v, w, ?_, ?_, ?_⟩
    · simp only [eB s h1]; exact (hh _).2.2 (Or.inl rfl)
    · simp only [eB t h2]; exact (hh _).2.2 (Or.inr succ)
    · intro r i n1 n2
      simp only [eB r i]
      refine lt_of_le_of_ne (hh _).1 (fun q => ?_)
      have Jinj : ∀ s', In N1 s' → J r = J s' → r = s' := fun s' h1 e => h.nm.cv_inj y (by rw [← hJ r i, ← hJ s' h1, e])
      rcases (hh _).2.1 q.symm with q | q
      · exact n1 (Jinj s h1 q)
      · exact n2 (Jinj t h2 (q.trans succ.symm))
  · -- the caps
    intro i
    obtain ⟨f, g, hfg⟩ := hc i
    refine ⟨f, g, ?_, ?_⟩
    · intro τ z e
      obtain ⟨i1, i2⟩ := rimc i τ z e
      have zz : z < mm M1 := by simp only [mm]; omega
      have F0 : (C y i).F (col N1 (XF (ξ y)) (J τ).val) (((z : ℕ) : ZMod (mm M1)).val : ℝ) = 0 := by rw [rval z zz, hJ τ i1]; exact e
      have q := (hfg (J τ) (z : ZMod (mm M1)) (H.rimJ y i _ _ F0)).2.2 F0
      rw [rval z zz] at q
      rcases τ with m | b
      · show PT4.Arith.aff f (if m ≤ N1 + 100 then a (J (.inl m)) else pt (m : ℝ)) + _ = 0
        rw [ite_eq_left (show m ≤ N1 + 100 from i1)]; exact q
      · exact q
    · intro z hz
      have zz : z < mm M1 := by simp only [mm]; omega
      by_cases k : ∃ t, okc N1 M1 (Fintype.card Λ) (XF (ξ y)) (Sum.elim (C y) (D y)) t (z : ZMod (mm M1)) ∧ (C y i).F (col N1 (XF (ξ y)) t.val) (z : ℝ) ≠ 0
      · obtain ⟨t, o, ne⟩ := k
        refine ⟨a t, fun e => ne ?_⟩
        have := (hfg t _ o).2.1 (by rw [rval z zz]; exact e)
        rwa [rval z zz] at this
      · exfalso
        -- the last column N1 + 100 is not on the rim, and a valid cell of the row off two columns exists
        have key : ∀ t : ZMod (N1 + Fintype.card Λ + 100 + 1), okc N1 M1 (Fintype.card Λ) (XF (ξ y)) (Sum.elim (C y) (D y)) t (z : ZMod (mm M1)) → (C y i).F (col N1 (XF (ξ y)) t.val) (z : ℝ) = 0 := fun t o => by_contra fun q => k ⟨t, o, q⟩
        obtain ⟨t1, o1, -, -⟩ := H.rowJ y (z : ZMod (mm M1)) 0 0
        obtain ⟨t2, o2, n2, -⟩ := H.rowJ y (z : ZMod (mm M1)) t1 t1
        obtain ⟨t3, o3, n3, n4⟩ := H.rowJ y (z : ZMod (mm M1)) t1 t2
        have e1 := key t1 o1; have e2 := key t2 o2; have e3 := key t3 o3
        have cne : ∀ t t' : ZMod (N1 + Fintype.card Λ + 100 + 1), t ≠ t' → col N1 (XF (ξ y)) t.val - col N1 (XF (ξ y)) t'.val ≠ 0 := by
          intro t t' q e
          exact q (ZMod.val_injective _ (col_inj hg (by rw [n]; exact ZMod.val_lt t) (by rw [n]; exact ZMod.val_lt t') (sub_eq_zero.1 e)))
        have la := (S0.ell i).1
        simp only [Ell.F] at e1 e2 e3
        have a12 := cne _ _ n2; have a13 := cne _ _ n3; have a23 := cne _ _ n4
        have s1 : (col N1 (XF (ξ y)) t2.val - col N1 (XF (ξ y)) t1.val) * (col N1 (XF (ξ y)) t2.val + col N1 (XF (ξ y)) t1.val - 2 * (C y i).c) = 0 := by
          have : (C y i).la * ((col N1 (XF (ξ y)) t2.val - col N1 (XF (ξ y)) t1.val) * (col N1 (XF (ξ y)) t2.val + col N1 (XF (ξ y)) t1.val - 2 * (C y i).c)) = 0 := by linear_combination e2 - e1
          exact (mul_eq_zero.1 this).resolve_left la.ne'
        have s2 : (col N1 (XF (ξ y)) t3.val - col N1 (XF (ξ y)) t1.val) * (col N1 (XF (ξ y)) t3.val + col N1 (XF (ξ y)) t1.val - 2 * (C y i).c) = 0 := by
          have : (C y i).la * ((col N1 (XF (ξ y)) t3.val - col N1 (XF (ξ y)) t1.val) * (col N1 (XF (ξ y)) t3.val + col N1 (XF (ξ y)) t1.val - 2 * (C y i).c)) = 0 := by linear_combination e3 - e1
          exact (mul_eq_zero.1 this).resolve_left la.ne'
        have s1' := (mul_eq_zero.1 s1).resolve_left a12
        have s2' := (mul_eq_zero.1 s2).resolve_left a13
        exact a23 (by linarith)

theorem Host_pre [Finite ι] (H : Host N1 M1 pl ξ C nb mb t0 r0 fb D W P Q zD zO zA) (y0 : Y) :
    Pre (N1 + Fintype.card Λ + 100 + 1) (mm M1) (fun y => col N1 (XF (ξ y))) (fun k => (k : ℝ)) (fun y => EE N1 M1 (Fintype.card Λ) (XF (ξ y)) (C y)) (okc N1 M1 (Fintype.card Λ) (XF (ξ y0)) (Sum.elim (C y0) (D y0))) := by
  have okE : ∀ y, okc N1 M1 (Fintype.card Λ) (XF (ξ y0)) (Sum.elim (C y0) (D y0)) = okc N1 M1 (Fintype.card Λ) (XF (ξ y)) (Sum.elim (C y) (D y)) := fun y =>
    funext fun t => funext fun r => propext (okc_same (H.sameJ y0 y) t r)
  have cb : ∀ y, gbase (N1 + Fintype.card Λ + 100 + 1) (mm M1) (col N1 (XF (ξ y))) (fun k => (k : ℝ)) (EE N1 M1 (Fintype.card Λ) (XF (ξ y)) (C y)) (okc N1 M1 (Fintype.card Λ) (XF (ξ y0)) (Sum.elim (C y0) (D y0))) =
      cbase N1 M1 (Fintype.card Λ) (XF (ξ y)) (Sum.elim (C y) (D y)) Sum.inl := fun y => by rw [okE y]; rfl
  have crd := H.K.nm.card
  refine { grid := H.K.grid, same := H.K.same', good := fun y => ?_, dist := fun y => ?_, rig := fun y V _ _ _ hV v F hF => ?_, ne := fun y y' ne Φ l l0 h => ?_ }
  · rw [cb]; exact cgood (H.sysJ y) (crd y)
  · have G := H.K.grid y
    refine ⟨fun k k' ne l e => ne (cvec_ne (sysJ_sub (H.sysJ y)) (crd y) e), fun k i l e => ?_, fun k i l e => ?_⟩
    · have := congrFun e 4
      have h : (EE N1 M1 (Fintype.card Λ) (XF (ξ y)) (C y) k).mu = l * 0 := this
      rw [mul_zero] at h; exact (G.pos k).2.ne' h
    · have := congrFun e 2
      have h : (EE N1 M1 (Fintype.card Λ) (XF (ξ y)) (C y) k).la = l * 0 := this
      rw [mul_zero] at h; exact (G.pos k).1.ne' h
  · obtain ⟨a₀, Ψ, ⟨y', hs⟩, hk⟩ := crig (g := Sum.inl) (H.sysJ y) (crd y) (fun a => ∃ y', ∀ t, a t = PT4.Arith.pt (col N1 (XF (ξ y')) t.val)) (rigE H y) hV v F (by rw [← cb y]; exact hF)
    refine ⟨y', Ψ.symm, fun t r o => ?_⟩
    obtain ⟨l, l0, hl⟩ := hk t r (by rw [← okE y]; exact o)
    refine ⟨l, l0, fun e => ?_⟩
    rw [hl, LinearEquiv.apply_symm_apply, hs]; rfl
  · obtain ⟨t, ht, hne⟩ := H.dist ne
    refine hne (col_core (n := N1 + Fintype.card Λ + 100 + 1) (m := mm M1) (by omega) (by simp only [mm]; omega) (H.K.input.small y) (H.K.input.small y') (E := EE N1 M1 (Fintype.card Λ) (XF (ξ y)) (C y))
      (E' := EE N1 M1 (Fintype.card Λ) (XF (ξ y')) (C y')) Φ l l0 (fun v => ?_) t ht)
    have := h v
    rwa [bv_gbase, bv_gbase] at this

end

/-! ## 2. Affine change -/
/-- a base whose vectors are, up to factors, the images under a linear map that keeps the constant function 1 -/
theorem good_tr {n m : ℕ} {κ : Type} {B B' : Base n m κ} (h : GoodK B) (Θ : F5 ≃ₗ[ℝ] F5) (h1 : Θ PT4.Dim.one = PT4.Dim.one) (hA : ∀ t c e, B'.A t c (Θ e) = B.A t c e)
    (hv : ∀ i, ∃ k : ℝ, 0 < k ∧ B'.v i = k • Θ (B.v i)) (hu : ∀ i, ∃ k : ℝ, 0 < k ∧ B'.u i = k • Θ (B.u i)) (hc : ∀ i, ∃ k : ℝ, 0 < k ∧ B'.cap i = k • Θ (B.cap i)) (ok : ∀ t c, B'.ok t c ↔ B.ok t c) : GoodK B' := by
  have val : ∀ {w w' : F5} (_ : ∃ k : ℝ, 0 < k ∧ w' = k • Θ w) (t c), ∃ k : ℝ, 0 < k ∧ B'.A t c w' = k * B.A t c w := by
    rintro w _ ⟨k, k0, rfl⟩ t c; exact ⟨k, k0, by rw [map_smul, hA, smul_eq_mul]⟩
  have sgn : ∀ {w w' : F5} (_ : ∃ k : ℝ, 0 < k ∧ w' = k • Θ w) (t c), (0 ≤ B.A t c w → 0 ≤ B'.A t c w') ∧ (B'.A t c w' = 0 ↔ B.A t c w = 0) := by
    intro w w' h t c
    obtain ⟨k, k0, e⟩ := val h t c
    rw [e]; exact ⟨mul_nonneg k0.le, by rw [mul_eq_zero, or_iff_right k0.ne']⟩
  have rimE : ∀ k t c, B'.rim k t c ↔ B.rim k t c := fun k t c => and_congr (sgn (hc k) t c).2 (ok t c)
  have okE : B'.ok = B.ok := funext fun t => funext fun c => propext (ok t c)
  have rimE' : B'.rim = B.rim := funext fun k => funext fun t => funext fun c => propext (rimE k t c)
  have A' : ∀ t c e, B'.A t c e = B.A t c (Θ.symm e) := fun t c e => by rw [← hA, LinearEquiv.apply_symm_apply]
  have ker : ∀ {w w' : F5} (_ : ∃ k : ℝ, 0 < k ∧ w' = k • Θ w) (e : F5), (∃ l : ℝ, Θ.symm e = l • w) → ∃ l : ℝ, e = l • w' := by
    rintro w _ ⟨k, k0, rfl⟩ e ⟨l, hl⟩
    refine ⟨l * k⁻¹, ?_⟩
    rw [smul_smul, mul_assoc, inv_mul_cancel₀ k0.ne', mul_one, ← map_smul, ← hl, LinearEquiv.apply_symm_apply]
  refine
    { hn := h.hn, hm := h.hm
      one := fun t c => by rw [← h1, hA]; exact h.one t c
      av := fun t c i => ⟨(sgn (hv i) t c).1 (h.av t c i).1, (sgn (hv i) t c).2.trans (h.av t c i).2⟩
      au := fun t c i => ⟨(sgn (hu i) t c).1 (h.au t c i).1, (sgn (hu i) t c).2.trans (h.au t c i).2⟩
      four := fun t c H h1 h2 h3 h4 => ?_
      nonneg := fun t c o k => (sgn (hc k) t c).1 (h.nonneg t c ((ok t c).1 o) k)
      off := fun k => ?_
      row := by rw [okE]; exact h.row
      col := by rw [okE]; exact h.col
      dom := by rw [okE, rimE']; exact h.dom
      dom' := by rw [okE, rimE']; exact h.dom'
      conn := by rw [okE]; exact h.conn
      kv := fun i e he => ker (hv i) e (h.kv i _ fun t c o z => by rw [← A']; exact he t c ((ok t c).2 o) ((sgn (hv i) t c).2.2 z))
      ku := fun i e he => ker (hu i) e (h.ku i _ fun t c o z => by rw [← A']; exact he t c ((ok t c).2 o) ((sgn (hu i) t c).2.2 z))
      kc := fun k e he => ker (hc k) e (h.kc k _ fun t c z => by rw [← A']; exact he t c ((rimE k t c).2 z)) }
  · have nul : ∀ {w w' : F5} (_ : ∃ k : ℝ, 0 < k ∧ w' = k • Θ w), H w' = 0 → (H ∘ₗ Θ.toLinearMap) w = 0 := by
      rintro w _ ⟨k, k0, rfl⟩ z
      rw [map_smul, smul_eq_mul] at z
      exact (mul_eq_zero.1 z).resolve_left k0.ne'
    obtain ⟨l, hl⟩ := h.four t c (H ∘ₗ Θ.toLinearMap) (nul (hv _) h1) (nul (hv _) h2) (nul (hu _) h3) (nul (hu _) h4)
    refine ⟨l, LinearMap.ext fun e => ?_⟩
    have := LinearMap.congr_fun hl (Θ.symm e)
    rw [LinearMap.smul_apply, A', ← LinearMap.smul_apply, ← this]
    show H e = H (Θ (Θ.symm e)); rw [LinearEquiv.apply_symm_apply]
  · obtain ⟨t, c, o, z⟩ := h.off k
    exact ⟨t, c, (ok t c).2 o, fun q => z ((rimE k t c).1 q)⟩

section

variable {S κ : Type} {n m : ℕ} {f : S → ℕ → ℝ} {g : ℕ → ℝ} {E : S → κ → Ell} {ok : ZMod n → ZMod m → Prop}

theorem Pre.tr (H : Pre n m f g E ok) {a : ℝ} (ha : 0 < a) (c d : ℝ) :
    Pre n m (fun s t => a * f s t + c) (fun r => g r + d) (fun s k => Etr a c d (E s k)) ok := by
  have Av : ∀ s t r e, (gbase n m (fun t => a * f s t + c) (fun r => g r + d) (fun k => Etr a c d (E s k)) ok).A t r (th c d ha e) = (gbase n m (f s) g (E s) ok).A t r e := fun s t r e => by
    rw [gA, gA]
    have e1 : pt (a * f s t.val + c) = mv a c (pt (f s t.val)) := (mv_pt a c _).symm
    have e2 : pt (g r.val + d) = mv 1 d (pt (g r.val)) := by rw [mv_pt, one_mul]
    rw [e1, e2, T_th']
  -- the vectors, with factors that do not depend on s
  have fac : ∀ i : ZMod n ⊕ ZMod m ⊕ κ, ∃ k : ℝ, 0 < k ∧ ∀ s, bv (gbase n m (fun t => a * f s t + c) (fun r => g r + d) (fun k => Etr a c d (E s k)) ok) i = k • th c d ha (bv (gbase n m (f s) g (E s) ok) i) := by
    intro i
    have T_ext := @PT4.Fb.T_ext
    rcases i with t | r | i
    · refine ⟨a ^ 2, by positivity, fun s => ?_⟩
      rw [bv_gbase, bv_gbase]
      apply (th c d ha).symm.injective
      refine T_ext fun x z => ?_
      rw [map_smul, LinearEquiv.symm_apply_apply, PT4.Fb.T_smul, T_A, ← T_sy, T_A, PT4.Fb.side_A c ha]
    · refine ⟨1, one_pos, fun s => ?_⟩
      rw [bv_gbase, bv_gbase]
      apply (th c d ha).symm.injective
      refine T_ext fun x z => ?_
      rw [map_smul, LinearEquiv.symm_apply_apply, PT4.Fb.T_smul, T_B, ← T_sy, T_B, PT4.Fb.side_B, one_mul]
    · exact ⟨1, one_pos, fun s => by rw [one_smul]; exact Etr_vec c d ha _⟩
  choose k k0 hk using fac
  refine { grid := fun s => ?_, same := fun s s' i t r ht hr => ?_, good := fun s => ?_, dist := fun s => ?_, rig := fun s V _ _ _ hV y F hF => ?_, ne := fun s s' ne Φ l l0 h => ?_ }
  · have G := H.grid s
    have a0 : a ≠ 0 := ha.ne'
    refine { hn := G.hn, hm := G.hm, hf := fun i j h1 h2 => ?_, hg := fun i j h1 h2 => ?_, pos := fun i => ⟨div_pos (G.pos i).1 (by positivity), (G.pos i).2⟩, nb0 := ?_, nb := ?_, bdA := ?_, bdB := ?_ }
    · have := mul_lt_mul_of_pos_left (G.hf i j h1 h2) ha
      show a * _ + c < a * _ + c; linarith
    · have := G.hg i j h1 h2
      show _ + d < _ + d; linarith
    · simp only [Etr_F c d ha]; exact G.nb0
    · simp only [Etr_F c d ha]; exact G.nb
    · simp only [Etr_F c d ha]; exact G.bdA
    · simp only [Etr_F c d ha]; exact G.bdB
  · simp only [Etr_F c d ha]; exact H.same s s' i t r ht hr
  · refine good_tr (H.good s) (th c d ha) ?_ (Av s) (fun i => ⟨k (.inl i), k0 _, hk (.inl i) s⟩) (fun i => ⟨k (.inr (.inl i)), k0 _, hk (.inr (.inl i)) s⟩) (fun i => ⟨k (.inr (.inr i)), k0 _, hk (.inr (.inr i)) s⟩) fun _ _ => Iff.rfl
    show PT4.Fb.thf a c d PT4.Dim.one = _
    ext i; fin_cases i <;> simp [PT4.Fb.thf, PT4.Dim.one]
  · -- distinct
    have sc : ∀ i j (l : ℝ), bv (gbase n m (fun t => a * f s t + c) (fun r => g r + d) (fun k => Etr a c d (E s k)) ok) j = l • bv (gbase n m (fun t => a * f s t + c) (fun r => g r + d) (fun k => Etr a c d (E s k)) ok) i →
        bv (gbase n m (f s) g (E s) ok) j = ((k j)⁻¹ * (l * k i)) • bv (gbase n m (f s) g (E s) ok) i := fun i j l e => by
      rw [hk, hk, smul_smul, ← map_smul, ← map_smul] at e
      have e := (th c d ha).injective e
      rw [← smul_smul, ← e, smul_smul, inv_mul_cancel₀ (k0 j).ne', one_smul]
    exact ⟨fun i j ne l e => (H.dist s).cc i j ne _ (sc (.inr (.inr i)) (.inr (.inr j)) l e), fun i j l e => (H.dist s).cv i j _ (sc (.inl j) (.inr (.inr i)) l e),
      fun i j l e => (H.dist s).cu i j _ (sc (.inr (.inl j)) (.inr (.inr i)) l e)⟩
  · obtain ⟨s', Ψ, hΨ⟩ := H.rig s V hV y F fun t r o i => ⟨(hF t r o i).1, (hF t r o i).2.trans (by rw [hk, map_smul, Av, smul_eq_mul, mul_eq_zero, or_iff_right (k0 i).ne'])⟩
    refine ⟨s', (th c d ha).symm.trans Ψ, fun t r o => ?_⟩
    obtain ⟨l, l0, hl⟩ := hΨ t r o
    refine ⟨l, l0, fun e => ?_⟩
    rw [LinearEquiv.trans_apply, hl, ← Av, LinearEquiv.apply_symm_apply]
  · refine H.ne s s' ne ((th c d ha).symm.toLinearMap ∘ₗ Φ ∘ₗ (th c d ha).toLinearMap) l l0 fun i => ?_
    have := h i
    rw [hk, hk, map_smul, smul_comm] at this
    have := smul_right_injective F5 (k0 i).ne' this
    show (th c d ha).symm (Φ (th c d ha _)) = _
    rw [this, ← map_smul, LinearEquiv.symm_apply_apply]

end

end PT4.Dm
