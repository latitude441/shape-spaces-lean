/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.SymmetryExactAnyDim.WideBoxes
public import Library.SymmetryExactAnyDim.OneFactor
public import Library.SymmetryExactAnyDim.Cube

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
ONE HOST OF DIMENSION r + 4 IS RIGID: a linear map that permutes the vertex rays and takes the columns to columns is one positive factor, and the two members of the family are the same.
The change of the frame is (e, w) -> (th e, w), and `T_sy` moves the evaluations. The valid cells of the last column with each S: `ok_valid`. So `kap` gives X s = X s', so s = s', and one factor on R^5. The link cells at distance 1 (`Mb.lnkX`) give the facts for `cub`.

Notes on the statements. No cited theorem.

=== STATEMENTS
* lst, k6 : ONE HOST OF DIMENSION r + 4 IS RIGID: a linear map that permutes the vertex rays and takes the columns to columns is one positive factor, and the two members of the family are the same.
* col_sur : Each column of the base is a column of the core
-/

/-! # Symmetry exact any dim: host rigid

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix

namespace PT4.Fdm.W.Sy

open PT4.Syd PT4.Syd.Wd PT4.Syd.Rw PT4.Dm PT4.Dm.W PT4.Fdm PT4.Fdm.W

open PT4.Dim (F5 FF Ix Base)

open PT4.Dim.K (GoodK)

open PT4.Dim.Lay (lnk)

open PT4.Arith (pt Ell)

open PT4.Cls (VV gvec)

open PT4.Fb (th)

section

variable {r : ℕ}

/-- the change of the frame -/
noncomputable def Fh (r : ℕ) {a : ℝ} (ha : 0 < a) (δ1 δ2 : ℝ) : FF r ≃ₗ[ℝ] FF r := (th δ1 δ2 ha).prodCongr (LinearEquiv.refl ℝ (Fin r → ℝ))

theorem Fh_sy {a : ℝ} (ha : 0 < a) (δ1 δ2 : ℝ) (w : FF r) : (Fh r ha δ1 δ2).symm w = ((th δ1 δ2 ha).symm w.1, w.2) := rfl

theorem Fv_TL (x z : ℝ) (S : Finset (Fin r)) (w : FF r) : PT4.Dim.TL (PT4.Arith.TL (pt x) (pt z)) S w = Fv x (vS z S) w := by
  rw [PT4.Dim.TL_apply, PT4.Ng.TL_all, Fv_vS]

theorem Fv_cell (x z : ℝ) (S : Finset (Fin r)) (w : FF r) : PT4.Dim.TL (PT4.Dim.Lay.cellF x z) S w = Fv x (vS z S) w := by
  rw [PT4.Dim.TL_apply, Fv_vS]
  simp only [PT4.Dim.Lay.cellF, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]; ring

theorem Fv_fr {a : ℝ} (ha : 0 < a) (δ1 δ2 x z : ℝ) (S : Finset (Fin r)) (w : FF r) : Fv x (vS z S) ((Fh r ha δ1 δ2).symm w) = Fv (a * x + δ1) (vS (z + δ2) S) w := by
  rw [← Fv_TL, ← Fv_TL, PT4.Dim.TL_apply, PT4.Dim.TL_apply, Fh_sy]
  congr 1
  have := PT4.Fb.T_sy δ1 δ2 ha (pt x) (pt z) w.1
  rw [PT4.Fb.mv_pt, PT4.Fb.mv_pt, one_mul] at this
  exact this.symm

theorem th3 {a : ℝ} (ha : 0 < a) (δ1 δ2 : ℝ) (v : F5) : th δ1 δ2 ha v 3 = v 3 - 2 * δ2 * v 4 := rfl

theorem th4 {a : ℝ} (ha : 0 < a) (δ1 δ2 : ℝ) (v : F5) : th δ1 δ2 ha v 4 = v 4 := rfl

theorem th_one {a : ℝ} (ha : 0 < a) (δ1 δ2 : ℝ) : th δ1 δ2 ha PT4.Dim.one = PT4.Dim.one := by
  rw [PT4.Fb.th_app]; show PT4.Fb.thf a δ1 δ2 _ = _
  ext i; fin_cases i <;> simp [PT4.Fb.thf, PT4.Dim.one]

end

section

variable {n m r N1 M1 c : ℕ} {κ ι0 Λ : Type}

/-- the names: the base names and the further names -/
def ixe : (ZMod n ⊕ ZMod m ⊕ κ) ⊕ (Fin r ⊕ Fin r ⊕ Λ) ≃ Ix n m κ r Λ where
  toFun | .inl (.inl t) => .v t | .inl (.inr (.inl c)) => .u c | .inl (.inr (.inr k)) => .cap k | .inr (.inl j) => .p j | .inr (.inr (.inl j)) => .q j | .inr (.inr (.inr l)) => .l l
  invFun | .v t => .inl (.inl t) | .u c => .inl (.inr (.inl c)) | .cap k => .inl (.inr (.inr k)) | .p j => .inr (.inl j) | .q j => .inr (.inr (.inl j)) | .l l => .inr (.inr (.inr l))
  left_inv := by rintro ((t | c | k) | j | j | l) <;> rfl
  right_inv := by rintro (t | c | k | j | j | l) <;> rfl

def gm (β : VV ι0 N1 M1 c ≃ ZMod n ⊕ ZMod m ⊕ κ) : VV ι0 N1 M1 c ⊕ (Fin r ⊕ Fin r ⊕ Λ) ≃ Ix n m κ r Λ := (β.sumCongr (Equiv.refl _)).trans ixe

/-- each column of the base is a column of the core -/
theorem col_sur (β : VV ι0 N1 M1 c ≃ ZMod n ⊕ ZMod m ⊕ κ) (hn : n = N1 + c + 100 + 1) (hc : ∀ t, ∃ t', β (.inl t) = .inl t') (t' : ZMod n) : ∃ t, β (.inl t) = .inl t' := by
  subst hn
  choose b hb using hc
  have bi : Function.Injective b := fun x y h => Sum.inl_injective (β.injective (by rw [hb, hb, h]))
  obtain ⟨t, rfl⟩ := (Finite.surjective_of_injective bi) t'
  exact ⟨t, hb t⟩

end

section

variable {r nb : ℕ} {J C : Type} {d : Pd r J} {A : Dat r J nb} {W Δ B : ℕ} {q : J → C} {Sg α κ : Type} {n m a0 c0 : ℕ} {fc : Sg → ℕ → ℝ} {gg : ℕ → ℝ} {E : Sg → κ → Ell}
  {ok : ZMod n → ZMod m → Prop} {xm : Sg → α → ℝ} {Q : ℕ} {g : Sg → C → FF r} {Bw N1 M1 c : ℕ} {ι0 : Type} {X : Sg → Finset ℝ} {C' : Sg → ι0 → Ell} {β : VV ι0 N1 M1 c ≃ ZMod n ⊕ ZMod m ⊕ κ} {a δ1 δ2 : ℝ} {ha : 0 < a}

/-- the list in the frame of the core -/
noncomputable def yl (d : Pd r J) (A : Dat r J nb) (q : J → C) (g : Sg → C → FF r) (fc : Sg → ℕ → ℝ) (gg : ℕ → ℝ) (E : Sg → κ → Ell) (ok : ZMod n → ZMod m → Prop) (β : VV ι0 N1 M1 c ≃ ZMod n ⊕ ZMod m ⊕ κ) {a : ℝ} (ha : 0 < a) (δ1 δ2 : ℝ) (s : Sg) :
    VV ι0 N1 M1 c ⊕ (Fin r ⊕ Fin r ⊕ (Kp r J ⊕ C)) → FF r := fun u => (Fh r ha δ1 δ2).symm (PT4.Fdm.W.XX d A q (g s) n m (fc s) gg (E s) ok (gm β u))

theorem lst [Finite J] [Finite C] [Finite κ] (w : Wide Bw n m fc gg E ok N1 M1 c ι0 X C' β a δ1 δ2 ha) (M : MovFam n m fc gg E ok xm Q) (H : ∀ s, PT4.Fdm.W.Mb d A W Δ B q (g s) n m a0 c0 (fc s) gg (E s) ok) (s : Sg) :
    Lst N1 M1 c (X s) (C' s) (yl d A q g fc gg E ok β ha δ1 δ2 s) := by
  have ce : ∀ {t : ZMod n} {ρ : ZMod m} (_ : ok t ρ) {p : ℝ} {z : ℕ} (_ : fc s t.val = a * p + δ1) (_ : gg ρ.val = z + δ2) (S : Finset (Fin r)) (u), 0 ≤ Fv p (vS (z : ℝ) S) (yl d A q g fc gg E ok β ha δ1 δ2 s u) := by
    intro t ρ o p z h1 h2 S u
    have := PT4.Dim.K.ok_valid (M.good s) (H s).c1 (t := t) (c := ρ) o S (gm β u)
    unfold yl
    rw [Fv_fr, ← h1, ← h2, ← Fv_TL]
    exact this
  refine { base := ?_, pp := fun j => ⟨.inr (.inl j), ?_⟩, qq := fun j => ⟨.inr (.inr (.inl j)), ?_⟩, last := fun z hz S u => ?_, two := fun j hj z hz u => ?_, pos := ?_ }
  · choose k k0 hk using w.vec s
    refine ⟨k, fun v => ⟨k0 v, ?_⟩⟩
    have e : ∀ b : ZMod n ⊕ ZMod m ⊕ κ, PT4.Fdm.W.XX d A q (g s) n m (fc s) gg (E s) ok (ixe (.inl b)) = (gvec n m (fc s) gg (E s) b, 0) := by rintro (t | c | k) <;> rfl
    show (Fh r ha δ1 δ2).symm (PT4.Fdm.W.XX d A q (g s) n m (fc s) gg (E s) ok (ixe (.inl (β v)))) = _
    rw [e, Fh_sy, hk, map_smul, LinearEquiv.symm_apply_apply]
  · show (Fh r ha δ1 δ2).symm (0, Pi.single j 1) = _
    rw [Fh_sy, map_zero]
  · show (Fh r ha δ1 δ2).symm (PT4.Dim.one, -Pi.single j 1) = _
    rw [Fh_sy]
    show ((th δ1 δ2 ha).symm PT4.Dim.one, _) = _
    rw [show (th δ1 δ2 ha).symm PT4.Dim.one = PT4.Dim.one by rw [LinearEquiv.symm_apply_eq, th_one]]
  · obtain ⟨t, ρ, o, h1, h2⟩ := w.last z hz
    exact ce o (h1 s) h2 S u
  · obtain ⟨t, ρ, o, h1, h2⟩ := w.two j hj z hz
    exact ce o (h1 s) h2 ∅ u
  · obtain ⟨la, hla⟩ := (H s).hpoly.pos
    refine ⟨la.comp (Fh r ha δ1 δ2).toLinearMap, fun u => ?_⟩
    show 0 < la (Fh r ha δ1 δ2 ((Fh r ha δ1 δ2).symm _))
    rw [LinearEquiv.apply_symm_apply]; exact hla _

/-- (k6): ONE HOST IS RIGID -/
theorem k6 [Finite J] [Finite C] [Finite κ] [Finite ι0] (w : Wide Bw n m fc gg E ok N1 M1 c ι0 X C' β a δ1 δ2 ha) (hB : Nat.card (Fin r ⊕ Fin r ⊕ (Kp r J ⊕ C)) ≤ Bw) (M : MovFam n m fc gg E ok xm Q) (H : ∀ s, PT4.Fdm.W.Mb d A W Δ B q (g s) n m a0 c0 (fc s) gg (E s) ok)
    (θ : FF r ≃ₗ[ℝ] EV (r + 5)) {x : Sg → Ix n m κ r (Kp r J ⊕ C) → EV (r + 5)} (hx : ∀ s u, x s u = θ (PT4.Fdm.W.XX d A q (g s) n m (fc s) gg (E s) ok u))
    (s s' : Sg) (Ψ : EV (r + 5) ≃ₗ[ℝ] EV (r + 5)) (τ : Ix n m κ r (Kp r J ⊕ C) ≃ Ix n m κ r (Kp r J ⊕ C)) (l : Ix n m κ r (Kp r J ⊕ C) → ℝ) (hΨ : ∀ u, 0 < l u ∧ Ψ (x s u) = l u • x s' (τ u))
    (hc : ∀ t : Fin n, τ (.v (t.val : ZMod n)) ∈ Set.range (fun t : Fin n => (Ix.v (t.val : ZMod n) : Ix n m κ r (Kp r J ⊕ C)))) : s = s' ∧ ∃ c0 : ℝ, 0 < c0 ∧ ∀ e, Ψ e = c0 • e := by
  classical
  let _ := Fintype.ofFinite ι0
  let _ := Fintype.ofFinite J
  let _ := Fintype.ofFinite C
  have hn : NeZero n := ⟨by have := w.neq; omega⟩
  let Ψw : FF r ≃ₗ[ℝ] FF r := θ.trans (Ψ.trans θ.symm)
  have Hw : ∀ u, Ψw (PT4.Fdm.W.XX d A q (g s) n m (fc s) gg (E s) ok u) = l u • PT4.Fdm.W.XX d A q (g s') n m (fc s') gg (E s') ok (τ u) := fun u => by
    show θ.symm (Ψ (θ _)) = _
    rw [← hx, (hΨ u).2, hx, map_smul, LinearEquiv.symm_apply_apply]
  let F := Fh r ha δ1 δ2
  let Ψc : FF r ≃ₗ[ℝ] FF r := F.trans (Ψw.trans F.symm)
  have cw : ∀ v, Ψw v = F (Ψc (F.symm v)) := fun v => by show _ = F (F.symm (Ψw (F (F.symm v)))); rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  let σ := (gm β).trans (τ.trans (gm β).symm)
  have Hc : ∀ u, Ψc (yl d A q g fc gg E ok β ha δ1 δ2 s u) = l (gm β u) • yl d A q g fc gg E ok β ha δ1 δ2 s' (σ u) := fun u => by
    show F.symm (Ψw (F (F.symm _))) = _ • F.symm (PT4.Fdm.W.XX _ _ _ _ _ _ _ _ _ _ (gm β ((gm β).symm (τ (gm β u)))))
    rw [LinearEquiv.apply_symm_apply, Hw, map_smul, Equiv.apply_symm_apply]
  obtain ⟨XX', κ0, κp, h1, h2⟩ := kap w.M86 (w.wk s) (w.wk s') (w.card s) (w.card s') (Finset.card_pos.1 (by rw [w.card s]; exact w.c0)) (w.left s) (w.left s') (lst w M H s) (lst w M H s')
    (by have a := w.big; rw [Nat.card_eq_fintype_card] at a hB; omega) Ψc σ (fun u => (hΨ _).1) Hc (fun t => by
      obtain ⟨t0, h0⟩ := w.col t
      obtain ⟨t1, h1⟩ := hc ⟨t0.val, ZMod.val_lt t0⟩
      obtain ⟨t2, h2⟩ := col_sur β w.neq w.col (t1.val : ZMod n)
      refine ⟨t2, ?_⟩
      show (gm β).symm (τ (ixe (.inl (β (.inl t))))) = _
      rw [h0, Equiv.symm_apply_eq]
      show τ (.v t0) = ixe (.inl (β (.inl t2)))
      rw [h2]
      have : ((t0.val : ℕ) : ZMod n) = t0 := ZMod.natCast_zmod_val t0
      rw [← this]; exact h1.symm)
  obtain rfl := w.inj s s' XX'
  refine ⟨rfl, κ0, κp, ?_⟩
  -- the window frame
  have q1 : ∀ e : F5, Ψw (e, 0) = κ0 • (e, 0) := fun e => by
    rw [cw]
    show F (Ψc ((th δ1 δ2 ha).symm e, 0)) = _
    rw [h1, map_smul]
    show κ0 • (th δ1 δ2 ha ((th δ1 δ2 ha).symm e), _) = _
    rw [LinearEquiv.apply_symm_apply]; rfl
  have q2 : ∀ j, (Ψw (es j)).1 3 = 0 ∧ (Ψw (es j)).1 4 = 0 := fun j => by
    have e : F.symm (es j) = es j := by show ((th δ1 δ2 ha).symm 0, _) = _; rw [map_zero]; rfl
    rw [cw, e]
    obtain ⟨a3, a4⟩ := h2 j
    refine ⟨?_, ?_⟩
    · show th δ1 δ2 ha (Ψc (es j)).1 3 = 0
      rw [th3, a3, a4]; ring
    · show th δ1 δ2 ha (Ψc (es j)).1 4 = 0
      rw [th4, a4]
  have sp : ∀ e : FF r, e = (e.1, 0) + ∑ j, e.2 j • es j := fun e => by
    refine Prod.ext ?_ (funext fun i => ?_)
    · rw [Prod.fst_add, Prod.fst_sum, Finset.sum_eq_zero fun j _ => by simp [es], add_zero]
    · rw [Prod.snd_add, Prod.snd_sum]; simp [es, Finset.sum_apply, Pi.single_apply]
  have q3 : ∀ (e : FF r) (i : Fin 5), (∀ j, (Ψw (es j)).1 i = 0) → (Ψw e).1 i = κ0 * e.1 i := fun e i hi => by
    conv_lhs => rw [sp e]
    rw [map_add, map_sum, q1, Prod.fst_add, Prod.fst_sum, Pi.add_apply, Finset.sum_apply, Finset.sum_eq_zero fun j _ => by rw [map_smul, Prod.smul_fst, Pi.smul_apply, hi, smul_zero], add_zero]
    rfl
  have q4 : ∀ j, (Ψw.symm (es j)).1 3 = 0 ∧ (Ψw.symm (es j)).1 4 = 0 := fun j => by
    have a := q3 (Ψw.symm (es j)) 3 fun j => (q2 j).1
    have b := q3 (Ψw.symm (es j)) 4 fun j => (q2 j).2
    rw [LinearEquiv.apply_symm_apply] at a b
    exact ⟨(mul_eq_zero.1 a.symm).resolve_left κp.ne', (mul_eq_zero.1 b.symm).resolve_left κp.ne'⟩
  have Hi : ∀ u, Ψw.symm (PT4.Fdm.W.XX d A q (g s) n m (fc s) gg (E s) ok u) = (l (τ.symm u))⁻¹ • PT4.Fdm.W.XX d A q (g s) n m (fc s) gg (E s) ok (τ.symm u) := fun u => by
    have a := Hw (τ.symm u)
    rw [τ.apply_symm_apply] at a
    apply Ψw.injective
    rw [LinearEquiv.apply_symm_apply, map_smul, a, smul_smul, inv_mul_cancel₀ (hΨ _).1.ne', one_smul]
  -- the cells
  have c1 : ∀ (j : Fin r) (i : Fin 4) (S : Finset (Fin r)), j ∈ S → ∀ u, 0 ≤ Fv (PT4.Dim.Lay.sq (A.M (j, false)) 0 1 i).1 (vS (PT4.Dim.Lay.sq (A.M (j, false)) 0 1 i).2 S) (PT4.Fdm.W.XX d A q (g s) n m (fc s) gg (E s) ok u) := fun j i S hS u => by
    obtain ⟨t, ρ, e, v, -⟩ := (H s).lnkX (j, false) i 1 S (Or.inr ⟨rfl, hS⟩) ∅
    have := v u
    rw [e, Fv_cell, Nat.cast_one] at this
    exact this
  obtain ⟨t, ρ, o, -, -⟩ := w.last 0 (by omega)
  have c0' : ∀ u, 0 ≤ Fv (fc s t.val) (vS (gg ρ.val) ∅) (PT4.Fdm.W.XX d A q (g s) n m (fc s) gg (E s) ok u) := fun u => by
    have := PT4.Dim.K.ok_valid (M.good s) (H s).c1 (t := t) (c := ρ) o ∅ u
    rw [← Fv_TL]; exact this
  have go : ∀ {x : ℝ} {v : VK r} (_ : ∀ u, 0 ≤ Fv x v (PT4.Fdm.W.XX d A q (g s) n m (fc s) gg (E s) ok u)) (u), 0 ≤ Fv x v (Ψw (PT4.Fdm.W.XX d A q (g s) n m (fc s) gg (E s) ok u)) ∧ 0 ≤ Fv x v (Ψw.symm (PT4.Fdm.W.XX d A q (g s) n m (fc s) gg (E s) ok u)) := fun {x v} h u =>
    ⟨by rw [Hw, Fv_smul]; exact mul_nonneg (hΨ _).1.le (h _), by rw [Hi, Fv_smul]; exact mul_nonneg (inv_pos.2 (hΨ _).1).le (h _)⟩
  have K := cub Ψw κp q1 q2 q4 (fun j => (A.M (j, false) : ℝ)) (x0 := fc s t.val) (z0 := gg ρ.val)
    (fun j i S hS => ⟨(go (c1 j i S hS) (.q j)).1, (go (c1 j i S hS) (.l (.inl (.inr (j, false))))).1⟩) (fun j => ⟨(go c0' (.p j)).1, (go c0' (.q j)).1⟩)
    (fun j i S hS => ⟨(go (c1 j i S hS) (.q j)).2, (go (c1 j i S hS) (.l (.inl (.inr (j, false))))).2⟩) (fun j => ⟨(go c0' (.p j)).2, (go c0' (.q j)).2⟩)
  intro e
  have := K (θ.symm e)
  have := congrArg θ this
  rw [map_smul, LinearEquiv.apply_symm_apply] at this
  rw [← this]
  show _ = θ (θ.symm (Ψ (θ (θ.symm e))))
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

end

end PT4.Fdm.W.Sy
