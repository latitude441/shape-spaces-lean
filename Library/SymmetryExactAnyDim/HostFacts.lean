/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.SymmetryExactAnyDim.OneHost
public import Library.FacetFamilyDim.Host
public import Library.SymmetryExactAnyDim.Polygon
public import Library.FacetFamilyNameless.Sym

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Let x s u = theta (XX s u), let x s be a polytope cone with the old forms h, p and the hidden forms f, and let each old form be > 0 at each vertex that is not a vector of the facets (`IsC`). Let `top`: all cells of one row c0 are in the valid set of the base. Then (old), (cinn), (h1), (k3), (k4a), (k4b), (k5) hold for the columns v 0, .., v (n-1) and R = the names IsC.

THE EASY PROPERTIES OF ONE HOST, FOR THE HOST OF DIMENSION d. `one_of`: the list `XX` over a moving base with one row in which all cells are valid has all properties `One` but (h2) and (k6), which are hypotheses here.
(h1) The cell (t, c0) is 0 at the column t and at the row side c0. A form >= 0 on all vertices that is 0 at an inner vertex and at a second vertex is a sum of facet forms; one of them is 0 at both, and it is hidden (`hid_of`). (k3) The column sides are sides of a convex polygon: a form that is 0 at three of them is 0. (k4a) The columns are the vectors with the coordinates 3, 4 and the R^r-part 0; each other vertex has a coordinate 4 or an R^r-part that is not 0. (k4b) If a vector in the plane of the columns is > 0 at a cell of each column, it is a positive sum of column sides; so no form that is > 0 at all columns is 0 there.
(k5) Each vertex is on a valid cell or on a pin, and all these forms are 0 at a column.

Notes on the statements. `top`, (h2), (k6) are hypotheses. No cited theorem.

=== STATEMENTS
* one_of : THE EASY PROPERTIES OF ONE HOST, FOR THE HOST OF DIMENSION d.
* hid_of : a hidden facet through an inner vertex and a second vertex
* hid_pos : a form >= 0 on the polytope with a zero at an inner vertex is > 0 where all hidden forms are > 0
-/

/-! # Symmetry exact any dim: host facts

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.Fdm.W.Sy

export PT4.Dm.W (Dat)

end PT4.Fdm.W.Sy

open Module Matrix

namespace PT4.Fdm.W.Sy

open PT4.Syd PT4.Dm PT4.Dm.W PT4.Fdm

open PT4.Dim (F5 FF Ix Base TL TL_base TL_pp TL_qq)

open PT4.Dim.K (GoodK ok_valid)

open PT4.Cls (Inc1 Grid)

open PT4.Arith (pt side Ell)

open PT4.Dim.Lay (slp lnk)

/-- a hidden facet through an inner vertex and a second vertex -/
theorem hid_of {m : ℕ} {U S I : Type} [Fintype U] [Fintype S] [Fintype I] {x : U → EV m} {f : S → EV m} {h : EV m} {p : I → EV m} (P : Dm.Pol x (Dm.fct h p f)) {u0 u : U}
    (inn : ∀ i : Option I, 0 < Dm.fct h p f (.inl i) ⬝ᵥ x u0) (T : Dual ℝ (EV m)) (Tn : ∀ u, 0 ≤ T (x u)) (T1 : T ≠ 0) (z0 : T (x u0) = 0) (z1 : T (x u) = 0) : ∃ s, f s ⬝ᵥ x u0 = 0 ∧ f s ⬝ᵥ x u = 0 := by
  obtain ⟨co, co0, hco⟩ := (PT4.Jl.Pol.sw P).comp (dv T) fun u => by rw [dotProduct_comm, dv_dot]; exact Tn u
  obtain ⟨F, hF⟩ : ∃ F, co F ≠ 0 := by
    by_contra k; push Not at k
    refine T1 (LinearMap.ext fun v => ?_)
    rw [← dv_dot, hco, Finset.sum_eq_zero fun F _ => by rw [k F, zero_smul], zero_dotProduct]; rfl
  have Fz : ∀ u, T (x u) = 0 → Dm.fct h p f F ⬝ᵥ x u = 0 := fun w hw => by
    rw [← dv_dot, hco, sum_dotProduct] at hw
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun F _ => by rw [smul_dotProduct, smul_eq_mul]; exact mul_nonneg (co0 F) (P.nn F w))).1 hw F (Finset.mem_univ _)
    rw [smul_dotProduct, smul_eq_mul] at this
    exact (mul_eq_zero.1 this).resolve_left hF
  rcases F with i | s
  · exact absurd (Fz _ z0) (inn i).ne'
  · exact ⟨s, Fz _ z0, Fz _ z1⟩

/-- a form >= 0 on the polytope with a zero at an inner vertex is > 0 where all hidden forms are > 0 -/
theorem hid_pos {m : ℕ} {U S I : Type} [Fintype U] [Fintype S] [Fintype I] {x : U → EV m} {f : S → EV m} {h : EV m} {p : I → EV m} (P : Dm.Pol x (Dm.fct h p f)) {u0 : U}
    (inn : ∀ i : Option I, 0 < Dm.fct h p f (.inl i) ⬝ᵥ x u0) (T : Dual ℝ (EV m)) (Tn : ∀ u, 0 ≤ T (x u)) (T1 : T ≠ 0) (z0 : T (x u0) = 0) {e : EV m} (he : ∀ s, 0 < f s ⬝ᵥ e) : 0 < T e := by
  obtain ⟨co, co0, hco⟩ := (PT4.Jl.Pol.sw P).comp (dv T) fun u => by rw [dotProduct_comm, dv_dot]; exact Tn u
  obtain ⟨F, hF⟩ : ∃ F, co F ≠ 0 := by
    by_contra k; push Not at k
    refine T1 (LinearMap.ext fun v => ?_)
    rw [← dv_dot, hco, Finset.sum_eq_zero fun F _ => by rw [k F, zero_smul], zero_dotProduct]; rfl
  have old0 : ∀ i, co (.inl i) = 0 := fun i => by
    have hw := z0
    rw [← dv_dot, hco, sum_dotProduct] at hw
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun F _ => by rw [smul_dotProduct, smul_eq_mul]; exact mul_nonneg (co0 F) (P.nn F u0))).1 hw (.inl i) (Finset.mem_univ _)
    rw [smul_dotProduct, smul_eq_mul] at this
    exact (mul_eq_zero.1 this).resolve_right (inn i).ne'
  rw [← dv_dot, hco, sum_dotProduct]
  have nn : ∀ F, 0 ≤ (co F • Dm.fct h p f F) ⬝ᵥ e := fun F => by
    rw [smul_dotProduct, smul_eq_mul]
    rcases F with i | s
    · rw [old0, zero_mul]
    · exact mul_nonneg (co0 _) (he s).le
  refine Finset.sum_pos' (fun F _ => nn F) ⟨F, Finset.mem_univ _, ?_⟩
  rcases F with i | s
  · exact absurd (old0 i) hF
  · rw [smul_dotProduct, smul_eq_mul]; exact mul_pos (lt_of_le_of_ne (co0 _) (Ne.symm hF)) (he s)

section

variable {r nb : ℕ} {J C : Type} {d : Pd r J} {A : Dat r J nb} {W Δ B : ℕ} {q : J → C} {Sg α κ I S : Type} [Fintype I] [Fintype S] {n m a0 c0 : ℕ} {fc : Sg → ℕ → ℝ} {gg : ℕ → ℝ} {E : Sg → κ → Ell}
  {ok : ZMod n → ZMod m → Prop} {xm : Sg → α → ℝ} {Q : ℕ} {g : Sg → C → FF r}

theorem one_of (M : MovFam n m fc gg E ok xm Q) (H : ∀ s, PT4.Fdm.W.Mb d A W Δ B q (g s) n m a0 c0 (fc s) gg (E s) ok) (top : ∃ c, ∀ t, ok t c)
    [Fintype (Ix n m κ r (Kp r J ⊕ C))] (θ : FF r ≃ₗ[ℝ] EV (r + 5)) {x : Sg → Ix n m κ r (Kp r J ⊕ C) → EV (r + 5)} (hx : ∀ s u, x s u = θ (PT4.Fdm.W.XX d A q (g s) n m (fc s) gg (E s) ok u))
    {f : Sg → S → EV (r + 5)} {h : Sg → EV (r + 5)} {p : Sg → I → EV (r + 5)} (P : ∀ s, Dm.Pol (x s) (Dm.fct (h s) (p s) (f s)))
    (inn : ∀ s u, ¬ PT4.Dm.W.IsC u → ∀ i : Option I, 0 < Dm.fct (h s) (p s) (f s) (.inl i) ⬝ᵥ x s u) (R : Finset (Ix n m κ r (Kp r J ⊕ C))) (hR : ∀ u, u ∈ R ↔ PT4.Dm.W.IsC u) (L : ℕ)
    (h2 : ∀ y y' (Ψ : EV (r + 5) ≃ₗ[ℝ] EV (r + 5)) (T : Finset (Fin n)) (τ : Fin n → Ix n m κ r (Kp r J ⊕ C)) (l : Fin n → ℝ), n ≤ T.card + L → Set.InjOn τ T → (∀ t ∈ T, 0 < l t ∧ Ψ (x y (.v (t.val : ZMod n))) = l t • x y' (τ t)) →
      ∃ t1 ∈ T, ∃ t2 ∈ T, ∃ t3 ∈ T, t1 ≠ t2 ∧ t1 ≠ t3 ∧ t2 ≠ t3 ∧ τ t1 ∈ Set.range (fun t : Fin n => (Ix.v (t.val : ZMod n) : Ix n m κ r (Kp r J ⊕ C))) ∧ τ t2 ∈ Set.range (fun t : Fin n => (Ix.v (t.val : ZMod n) : Ix n m κ r (Kp r J ⊕ C))) ∧ τ t3 ∈ Set.range (fun t : Fin n => (Ix.v (t.val : ZMod n) : Ix n m κ r (Kp r J ⊕ C))))
    (k6 : ∀ y y' (Ψ : EV (r + 5) ≃ₗ[ℝ] EV (r + 5)) (τ : Ix n m κ r (Kp r J ⊕ C) ≃ Ix n m κ r (Kp r J ⊕ C)) (l : Ix n m κ r (Kp r J ⊕ C) → ℝ), (∀ u, 0 < l u ∧ Ψ (x y u) = l u • x y' (τ u)) →
      (∀ t : Fin n, τ (.v (t.val : ZMod n)) ∈ Set.range (fun t : Fin n => (Ix.v (t.val : ZMod n) : Ix n m κ r (Kp r J ⊕ C)))) → y = y' ∧ ∃ c0 : ℝ, 0 < c0 ∧ ∀ e, Ψ e = c0 • e) [Nonempty Sg] :
    One x f h p (fun t : Fin n => (Ix.v (t.val : ZMod n) : Ix n m κ r (Kp r J ⊕ C))) R L := by
  classical
  obtain ⟨s0⟩ := ‹Nonempty Sg›
  have := (H s0).nn.1; have := (H s0).nn.2
  have n4 : 4 ≤ n := (M.good s0).hn
  have vv : ∀ t : Fin n, ((t.val : ZMod n)).val = t.val := fun t => ZMod.val_cast_of_lt t.2
  have ran : ∀ t : ZMod n, ∃ t' : Fin n, (t'.val : ZMod n) = t := fun t => ⟨⟨t.val, ZMod.val_lt t⟩, ZMod.natCast_zmod_val t⟩
  have nC : ∀ t : ZMod n, ¬ PT4.Dm.W.IsC (.v t : Ix n m κ r (Kp r J ⊕ C)) := fun t ⟨c, hc⟩ => by cases hc
  have cinn := fun s (t : Fin n) => inn s (.v (t.val : ZMod n)) (nC _)
  -- a form on FF r with a zero at a column gives a hidden facet
  have fr : ∀ s (T : Dual ℝ (FF r)), (∀ u, 0 ≤ T (PT4.Fdm.W.XX d A q (g s) n m (fc s) gg (E s) ok u)) → T (PT4.Dim.one, 0) = 1 → ∀ t u, T (PT4.Fdm.W.XX d A q (g s) n m (fc s) gg (E s) ok (.v t)) = 0 → T (PT4.Fdm.W.XX d A q (g s) n m (fc s) gg (E s) ok u) = 0 →
      ∃ (s' : S) (t' : Fin n), f s s' ⬝ᵥ x s (.v (t'.val : ZMod n)) = 0 ∧ f s s' ⬝ᵥ x s u = 0 ∧ (t'.val : ZMod n) = t := fun s T T0 T1 t u z0 z1 => by
    obtain ⟨t', rfl⟩ := ran t
    have e : ∀ u, (T.comp θ.symm.toLinearMap) (x s u) = T (PT4.Fdm.W.XX d A q (g s) n m (fc s) gg (E s) ok u) := fun u => by
      rw [hx]; show T (θ.symm (θ _)) = _; rw [LinearEquiv.symm_apply_apply]
    obtain ⟨s', a, b⟩ := hid_of (P s) (cinn s t') (T.comp θ.symm.toLinearMap) (fun u => by rw [e]; exact T0 u) (fun k => by
      have := LinearMap.congr_fun k (θ (PT4.Dim.one, 0))
      change T (θ.symm (θ _)) = 0 at this
      rw [LinearEquiv.symm_apply_apply, T1] at this; exact one_ne_zero this) ((e _).trans z0) ((e u).trans z1)
    exact ⟨s', t', a, b, rfl⟩
  have cel : ∀ s t c T, (gbase n m (fc s) gg (E s) ok).valid (wL d A (dg d q (g s)) (g s)) t c T → ∀ u, TL ((gbase n m (fc s) gg (E s) ok).A t c) T (PT4.Fdm.W.XX d A q (g s) n m (fc s) gg (E s) ok u) = 0 →
      ∃ (s' : S) (t' : Fin n), f s s' ⬝ᵥ x s (.v (t'.val : ZMod n)) = 0 ∧ f s s' ⬝ᵥ x s u = 0 ∧ (t'.val : ZMod n) = t := fun s t c T v u z =>
    fr s _ v (by rw [TL_base]; exact (M.good s).one t c) t u (by
      show TL _ T ((gbase n m (fc s) gg (E s) ok).v t, 0) = 0
      rw [TL_base]; exact ((M.good s).av t c t).2.2 (.inl rfl)) z
  have okv := fun s {t c} (o : ok t c) T => ok_valid (M.good s) (H s).c1 (t := t) (c := c) o T
  -- the plane of the columns
  have em0 : ∀ s (t : ZMod n), PT4.Fdm.W.XX d A q (g s) n m (fc s) gg (E s) ok (.v t) = (PT4.Nls.em (side n (fc s) t.val), 0) := fun s t => rfl
  have k3 : ∀ s (φ : EV (r + 5)) (t1 t2 t3 : Fin n), t1 ≠ t2 → t1 ≠ t3 → t2 ≠ t3 → φ ⬝ᵥ x s (.v (t1.val : ZMod n)) = 0 → φ ⬝ᵥ x s (.v (t2.val : ZMod n)) = 0 → φ ⬝ᵥ x s (.v (t3.val : ZMod n)) = 0 → ∀ w, φ ⬝ᵥ θ (PT4.Nls.em w, 0) = 0 := by
    intro s φ t1 t2 t3 n1 n2 n3 z1 z2 z3 w
    let ψ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := (vd φ).comp (θ.toLinearMap.comp ((LinearMap.inl ℝ F5 (Fin r → ℝ)).comp PT4.Nls.em))
    have cz : ∀ t : Fin n, φ ⬝ᵥ x s (.v (t.val : ZMod n)) = 0 → ψ (side n (fc s) ((t.val : ZMod n)).val) = 0 := fun t ht => by rw [hx, em0] at ht; exact ht
    have ci : ∀ {a b : Fin n}, a ≠ b → (a.val : ZMod n) ≠ b.val := fun {a b} k e => k (Fin.ext (by rw [← vv a, ← vv b, e]))
    by_contra k
    have := PT4.Syd.Pg.two' (M.grid s).hf (by omega) ψ (fun e => k (LinearMap.congr_fun e w)) {(t1.val : ZMod n), (t2.val : ZMod n), (t3.val : ZMod n)} (by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      exacts [cz _ z1, cz _ z2, cz _ z3])
    rw [Finset.card_eq_three.2 ⟨_, _, _, ci n1, ci n2, ci n3, rfl⟩] at this
    omega
  -- a form that is 0 on the columns
  have offp : ∀ s (v : FF r), (v.1 3 ≠ 0 ∨ v.1 4 ≠ 0 ∨ v.2 ≠ 0) → ∃ φ : EV (r + 5), (∀ t : Fin n, φ ⬝ᵥ x s (.v (t.val : ZMod n)) = 0) ∧ φ ⬝ᵥ θ v ≠ 0 := by
    intro s v hv
    have mk : ∀ T : Dual ℝ (FF r), (∀ w, T (PT4.Nls.em w, 0) = 0) → T v ≠ 0 → ∃ φ : EV (r + 5), (∀ t : Fin n, φ ⬝ᵥ x s (.v (t.val : ZMod n)) = 0) ∧ φ ⬝ᵥ θ v ≠ 0 := fun T h1 h2 =>
      ⟨dv (T.comp θ.symm.toLinearMap), fun t => by rw [dv_dot, hx, em0]; show T (θ.symm (θ _)) = 0; rw [LinearEquiv.symm_apply_apply]; exact h1 _,
        by rw [dv_dot]; show T (θ.symm (θ _)) ≠ 0; rw [LinearEquiv.symm_apply_apply]; exact h2⟩
    rcases hv with k | k | k
    · exact mk ((LinearMap.proj 3).comp (LinearMap.fst ℝ F5 (Fin r → ℝ))) (fun w => rfl) k
    · exact mk ((LinearMap.proj 4).comp (LinearMap.fst ℝ F5 (Fin r → ℝ))) (fun w => rfl) k
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 k
      exact mk ((LinearMap.proj j).comp (LinearMap.snd ℝ F5 (Fin r → ℝ))) (fun w => rfl) hj
  refine ⟨fun a b e => Fin.ext (by have := congrArg ZMod.val (Ix.v.inj e); rwa [vv, vv] at this), fun s u i hi => ?_, cinn, ?_, h2, ?_, ?_, ?_, ?_, k6⟩
  · rw [hR]; by_contra k; exact (inn s u k i).ne' hi
  · -- the hub
    obtain ⟨c, hc⟩ := top
    refine ⟨.u c, fun s t => ?_⟩
    obtain ⟨s', t', a, b, e⟩ := cel s (t.val : ZMod n) c ∅ (okv s (hc _) ∅) (.u c) (by
      show TL _ ∅ ((gbase n m (fc s) gg (E s) ok).u c, 0) = 0
      rw [TL_base]; exact ((M.good s).au _ c c).2.2 (.inl rfl))
    rw [e] at a; exact ⟨s', a, b⟩
  · intro s φ t1 t2 t3 n1 n2 n3 z1 z2 z3 t
    rw [hx, em0]; exact k3 s φ t1 t2 t3 n1 n2 n3 z1 z2 z3 _
  · -- a vertex that is no column
    intro s u hu
    rw [hx]
    refine offp s _ ?_
    rcases u with t | c | k | j | j | a
    · obtain ⟨t', rfl⟩ := ran t; exact absurd ⟨t', rfl⟩ hu
    · refine Or.inr (Or.inl ?_)
      show side m gg c.val 2 ≠ 0
      unfold side; split_ifs <;> simp
    · exact Or.inr (Or.inl ((M.grid s).pos k).2.ne')
    · refine Or.inr (Or.inr fun e => ?_)
      have := congrFun (show (Pi.single j 1 : Fin r → ℝ) = 0 from e) j
      simp at this
    · refine Or.inr (Or.inr fun e => ?_)
      have := congrFun (show (-Pi.single j 1 : Fin r → ℝ) = 0 from e) j
      simp at this
    · exact Or.inr (Or.inl ((H s).w4 a).ne')
  · -- a vector on which all hidden forms are > 0
    intro s e he hφ
    obtain ⟨φ, φ0, φ1⟩ := hφ
    obtain ⟨v, rfl⟩ := θ.surjective e
    by_contra k
    have pl : ¬ (v.1 3 ≠ 0 ∨ v.1 4 ≠ 0 ∨ v.2 ≠ 0) := fun h => k (offp s v h)
    push Not at pl
    obtain ⟨v3, v4, v2⟩ := pl
    have ev : v = (PT4.Nls.em ![v.1 0, v.1 1, v.1 2], 0) := Prod.ext (by ext i; fin_cases i <;> simp [PT4.Nls.em, v3, v4]) v2
    have ps : ∀ t < n, 0 < ![v.1 0, v.1 1, v.1 2] 0 + ![v.1 0, v.1 1, v.1 2] 1 * fc s t + ![v.1 0, v.1 1, v.1 2] 2 * fc s t ^ 2 := fun t ht => by
      obtain ⟨c, o, -⟩ := (M.good s).col (t : ZMod n) 0 0
      have T0 : ∀ u, 0 ≤ (TL ((gbase n m (fc s) gg (E s) ok).A (t : ZMod n) c) ∅) (PT4.Fdm.W.XX d A q (g s) n m (fc s) gg (E s) ok u) := okv s o ∅
      have e : ∀ u, ((TL ((gbase n m (fc s) gg (E s) ok).A (t : ZMod n) c) ∅).comp θ.symm.toLinearMap) (θ u) = TL ((gbase n m (fc s) gg (E s) ok).A (t : ZMod n) c) ∅ u := fun u => by
        show TL _ _ (θ.symm (θ _)) = _; rw [LinearEquiv.symm_apply_apply]
      have := hid_pos (P s) (cinn s ⟨t, ht⟩) ((TL ((gbase n m (fc s) gg (E s) ok).A (t : ZMod n) c) ∅).comp θ.symm.toLinearMap) (fun u => by rw [hx, e]; exact T0 u) (fun k => by
        have := LinearMap.congr_fun k (θ (PT4.Dim.one, 0))
        rw [e, TL_base, (M.good s).one] at this; exact one_ne_zero this) (by
          rw [hx, e]
          show TL _ ∅ ((gbase n m (fc s) gg (E s) ok).v (t : ZMod n), 0) = 0
          rw [TL_base]; exact ((M.good s).av _ c _).2.2 (.inl rfl)) he
      rw [e, ev, TL_base] at this
      have tv : ((t : ZMod n)).val = t := ZMod.val_cast_of_lt ht
      have q : (gbase n m (fc s) gg (E s) ok).A (t : ZMod n) c (PT4.Nls.em ![v.1 0, v.1 1, v.1 2]) = PT4.Arith.TL (pt (fc s (t : ZMod n).val)) (pt (gg c.val)) (PT4.Nls.em ![v.1 0, v.1 1, v.1 2]) := rfl
      rw [q, tv, PT4.Ng.TL_em] at this
      exact this
    have := PT4.Fw.pos_in (n := n) (f := fc s) (by omega) (M.grid s).hf ((vd φ).comp (θ.toLinearMap.comp ((LinearMap.inl ℝ F5 (Fin r → ℝ)).comp PT4.Nls.em))) (fun t ht => by
      have := φ1 ⟨t, ht⟩
      rw [hx, em0] at this
      rw [show ((((⟨t, ht⟩ : Fin n).val : ℕ) : ZMod n)).val = t from ZMod.val_cast_of_lt ht] at this
      exact this) ps
    have q : ((vd φ).comp (θ.toLinearMap.comp ((LinearMap.inl ℝ F5 (Fin r → ℝ)).comp PT4.Nls.em))) ![v.1 0, v.1 1, v.1 2] = φ ⬝ᵥ θ v := by rw [ev]; rfl
    rw [q, φ0] at this; exact lt_irrefl _ this
  · -- each vertex is on a hidden facet with a column
    intro s u
    have B' := M.good s
    suffices k : ∃ (s' : S) (t' : Fin n), f s s' ⬝ᵥ x s (.v (t'.val : ZMod n)) = 0 ∧ f s s' ⬝ᵥ x s u = 0 by
      obtain ⟨s', t', a, b⟩ := k; exact ⟨s', t', a, b⟩
    have c' : ∀ t c T, (gbase n m (fc s) gg (E s) ok).valid (wL d A (dg d q (g s)) (g s)) t c T → TL ((gbase n m (fc s) gg (E s) ok).A t c) T (PT4.Fdm.W.XX d A q (g s) n m (fc s) gg (E s) ok u) = 0 →
        ∃ (s' : S) (t' : Fin n), f s s' ⬝ᵥ x s (.v (t'.val : ZMod n)) = 0 ∧ f s s' ⬝ᵥ x s u = 0 := fun t c T v z => by
      obtain ⟨s', t', a, b, -⟩ := cel s t c T v u z; exact ⟨s', t', a, b⟩
    rcases u with t | c | k | j | j | (⟨j, i⟩ | l) | c
    · obtain ⟨c, o, -⟩ := B'.col t 0 0
      refine c' t c ∅ (okv s o ∅) ?_
      show TL _ ∅ ((gbase n m (fc s) gg (E s) ok).v t, 0) = 0
      rw [TL_base]; exact (B'.av t c t).2.2 (.inl rfl)
    · obtain ⟨t, o, -⟩ := B'.row c 0 0
      refine c' t c ∅ (okv s o ∅) ?_
      show TL _ ∅ ((gbase n m (fc s) gg (E s) ok).u c, 0) = 0
      rw [TL_base]; exact (B'.au t c c).2.2 (.inl rfl)
    · obtain ⟨t, c, z, o⟩ : ∃ t c, (gbase n m (fc s) gg (E s) ok).rim k t c := by
        by_contra no
        push Not at no
        obtain ⟨a, ha⟩ := B'.kc k (Pi.single 0 1) fun t c h => absurd h (no t c)
        obtain ⟨b, hb⟩ := B'.kc k (Pi.single 1 1) fun t c h => absurd h (no t c)
        have a0 : a ≠ 0 := fun h => by have := congrFun ha 0; rw [h, zero_smul] at this; simp at this
        have e1 := congrFun ha 1; have e2 := congrFun hb 1
        simp only [Pi.smul_apply, smul_eq_mul] at e1 e2
        have : (gbase n m (fc s) gg (E s) ok).cap k 1 = 0 := by
          have : (0 : ℝ) = a * (gbase n m (fc s) gg (E s) ok).cap k 1 := by simpa using e1
          exact (mul_eq_zero.1 this.symm).resolve_left a0
        rw [this] at e2; simp at e2
      refine c' t c ∅ (okv s o ∅) ?_
      show TL _ ∅ ((gbase n m (fc s) gg (E s) ok).cap k, 0) = 0
      rw [TL_base]; exact z
    · obtain ⟨c, o, -⟩ := B'.col 0 0 0
      refine c' 0 c ∅ (okv s o ∅) ?_
      show TL _ ∅ (PT4.Dim.pp j) = 0
      rw [TL_pp]; simp
    · obtain ⟨c, o, -⟩ := B'.col 0 0 0
      refine c' 0 c {j} (okv s o {j}) ?_
      show TL _ {j} (PT4.Dim.qq j) = 0
      rw [TL_qq (B'.one 0 c)]; simp
    · have h := H s
      have hs : ∑ l, slp r i l * ind (∅ : Finset (Fin r)) l = dk (0 : Fin 6) := by rw [ind_e]; exact dk_t0 (by simp)
      obtain ⟨t, c, e, v⟩ := rim_at (G := g s) h.P h.hD h.Pn.s01 h.H j i 0
      have v := v ∅ fun a => (L_rim h.P h.hD h.Pn.sep h.Pn.s01 h.bd j i 0 (ind_box ∅) hs a).1
      refine c' t c ∅ v ?_
      rw [e, TL_ind]
      exact (ycap_cell h.P (h.hD j).1 (h.hD j).2 (h.Pn.s01 j) i i 0 (ind_box ∅) hs rfl rfl).1 rfl
    · have h := H s
      obtain ⟨t, c, e, v, -⟩ := (H s).lnkX l 0 2 ∅ (Or.inl ⟨rfl, by simp⟩) ∅
      refine c' t c ∅ v ?_
      rw [e, TL_ind]
      exact (L_lnk h.P h.hD h.Pn.s01 h.bd l 0 (ind_box ∅) (Or.inl ⟨by norm_num, ind_not (by simp)⟩) _).2 rfl
    · obtain ⟨j, rfl⟩ := (H s).Pn.sur c
      obtain ⟨Q', q1, ⟨t, q2⟩, q3, q4⟩ := (H s).pin_known j
      obtain ⟨s', t', a, b, -⟩ := fr s _ ((H s).pinX j) (by unfold Pd.pin; rw [pnt_all]; simp [PT4.Dim.one]) t _ (q3 _ q2) ((H s).pin_vec j)
      exact ⟨s', t', a, b⟩

end

end PT4.Fdm.W.Sy
