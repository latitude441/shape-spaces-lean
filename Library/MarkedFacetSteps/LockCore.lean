/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetSteps.LockIntegers

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Definitions. `HB`: The base host for the point y. `lkf`: The function (x - m)² + (z - b₀)² - 4 on the base. `lk`: The linking cap l_{m,j} with the values (x - m)² + (z - b₀)² - 4 + 3 s_j. `C2W`: CONDITION (C2) OF THE PAPER for one point y: for each j there are two integers m ≠ m' with the linking caps in U, such that the pairs of the cells (m ± 2, b₀), (m, b₀ ± 2) with all J that do not contain j and of the cells (m ± 1, b₀), (m, b₀ ± 1) with all J that contain j are valid.

=== STATEMENTS
* win_same : The window has the same cells for all y
* okW_same : The outer cells are the same for all y
* cap_same : The caps are zero at the same cells for all y
* rgW : Planar data that satisfy the conditions of the caps at the outer cells are the columns of a point y'
* arith_core : THE POINT y', for a family with the properties `Core`: if the integer vertices of A' and all vertices of B' are at their places pt(k), then A' is the polygon of the columns of a point y'
* four_circ : a function of the base that is zero at the four points (m ± ρ, b), (m, b ± ρ) is a multiple of the circle through them
* c2_of : (C2) of the paper gives (C2) of the abstract lock
* lock_core : THE LOCK, for a family with the properties `Core`: a host system of the point y belongs to a point y' and one linear bijection
-/

/-! # Marked facet steps: lock core

An extract: this file holds only a part of the declarations of a larger file. -/

open Module

namespace PaperM

open PT4.Dim (Base F5 FF Ix TL one pp qq TL_apply TL_base TL_pp TL_qq)

open PT4.Dim.K (GoodK RigFor bv cbase cgood Mx plane ok_valid)

open PT4.Red hiding val aff

open PT4.Arith hiding Layout Inc rim HasRim Exist layout exist form_val out known vec_ne vec_pos cap_pos off TL TL_apply middle ok1' ok2' ok_free row_free col_free connected

open PT4.Cls (VV EE gv okc Sys0 layout0 PG sv Same okc_same)

open PT4.Per (Core Names XF cv In Nxt Cvx CapOK)

section

variable {Λ Y ι : Type} [Fintype Λ] {N M : ℕ} {pl : Λ → ℕ} {ξ : Y → Λ → ℝ} {C : Y → ι → Ell} {k0 b0 H : ℕ}

/-- the base host for the point y -/
noncomputable abbrev HB (N M : ℕ) (ξ : Y → Λ → ℝ) (C : Y → ι → Ell) (k0 b0 H : ℕ) (y : Y) := pbase N M (Fintype.card Λ) (XF (ξ y)) (C y) k0 b0 H

/-- the window has the same cells for all y -/
theorem win_same (nm : Names N pl ξ) (hk : k0 + H < N) (y y' : Y) (t : ZMod (N + Fintype.card Λ + 100 + 1)) (r : ZMod (mm M)) (w : Win N M (Fintype.card Λ) (XF (ξ y)) k0 b0 H t r) :
    Win N M (Fintype.card Λ) (XF (ξ y')) k0 b0 H t r := by
  obtain ⟨τ, i, e, e'⟩ := nm.col_tau y y' (ZMod.val_lt t)
  obtain ⟨w1, w2⟩ := w
  refine ⟨?_, w2⟩
  rw [e, abs_le] at w1
  rw [e', abs_le]
  constructor
  · by_cases q : H ≤ k0
    · have q' : ((k0 - H : ℕ) : ℝ) = k0 - H := Nat.cast_sub q
      have h1 : ¬ cv (ξ y) τ < cv (ξ y) (.inl (k0 - H)) := not_lt.2 (by show ((k0 - H : ℕ) : ℝ) ≤ _; rw [q']; linarith [w1.1])
      rw [nm.ordt_iff y y'] at h1
      have h1 : ((k0 - H : ℕ) : ℝ) ≤ cv (ξ y') τ := not_lt.1 h1
      rw [q'] at h1; linarith
    · have p := PT4.Per.cv_nonneg (y := y') nm τ
      have : (k0 : ℝ) ≤ H := by exact_mod_cast (not_le.1 q).le
      linarith
  · have h1 : ¬ cv (ξ y) (.inl (k0 + H)) < cv (ξ y) τ := not_lt.2 (by show _ ≤ ((k0 + H : ℕ) : ℝ); push_cast; linarith [w1.2])
    rw [nm.ordt_iff y y'] at h1
    have h1 : cv (ξ y') τ ≤ ((k0 + H : ℕ) : ℝ) := not_lt.1 h1
    push_cast at h1; linarith

/-- the outer cells are the same for all y -/
theorem okW_same (K : Core N M pl ξ C) (hk : k0 + H < N) (y y' : Y) (t : ZMod (N + Fintype.card Λ + 100 + 1)) (r : ZMod (mm M)) :
    okW N M (Fintype.card Λ) (XF (ξ y)) (C y) k0 b0 H t r ↔ okW N M (Fintype.card Λ) (XF (ξ y')) (C y') k0 b0 H t r :=
  and_congr (okc_same (K.same' y y') t r) (not_congr ⟨win_same K.nm hk y y' t r, win_same K.nm hk y' y t r⟩)

/-- the caps are zero at the same cells for all y -/
theorem cap_same (K : Core N M pl ξ C) (y y' : Y) (k) (t : ZMod (N + Fintype.card Λ + 100 + 1)) (r : ZMod (mm M)) :
    (HB N M ξ C k0 b0 H y).A t r ((HB N M ξ C k0 b0 H y).cap k) = 0 ↔ (HB N M ξ C k0 b0 H y').A t r ((HB N M ξ C k0 b0 H y').cap k) = 0 := by
  rw [pcap, pcap]; exact (K.same' y y' k t.val r.val (ZMod.val_lt t) (ZMod.val_lt r)).2

/-- planar data that satisfy the conditions of the caps at the outer cells are the columns of a point y' -/
theorem rgW (K : Core N M pl ξ C) (W : ∀ y, WinOk N M (Fintype.card Λ) (XF (ξ y)) (C y) k0 b0 H) (y : Y) (a : ZMod (N + Fintype.card Λ + 100 + 1) → ℝ × ℝ) (pa : Poly a)
    (ha : ∀ t, ∀ k : ℕ, col N (XF (ξ y)) t.val = k → a t = pt (k : ℝ))
    (hc : ∀ i : ι, ∃ f g : Fin 3 → ℝ, ∀ t r, okW N M (Fintype.card Λ) (XF (ξ y)) (C y) k0 b0 H t r → 0 ≤ PT4.Arith.aff f (a t) + PT4.Arith.aff g (pt (r.val : ℝ)) ∧
      (PT4.Arith.aff f (a t) + PT4.Arith.aff g (pt (r.val : ℝ)) = 0 ↔ (C y i).F (col N (XF (ξ y)) t.val) (r.val : ℝ) = 0)) :
    ∃ y', ∀ t, a t = pt (col N (XF (ξ y')) t.val) := by
  have hX := K.nm.card y
  have S0 := K.sys y
  have hg := K.nm.good y
  have n := K.nm.nn_eq y
  have val : ∀ t : ℕ, t < N + Fintype.card Λ + 100 + 1 → ((t : ℕ) : ZMod (N + Fintype.card Λ + 100 + 1)).val = t := fun t ht => ZMod.val_cast_of_lt ht
  have rval : ∀ z : ℕ, z < mm M → ((z : ℕ) : ZMod (mm M)).val = z := fun z hz => ZMod.val_cast_of_lt hz
  have idx : ∀ τ : ℕ ⊕ Λ, ∃ t : ZMod (N + Fintype.card Λ + 100 + 1), In N τ → col N (XF (ξ y)) t.val = cv (ξ y) τ := by
    intro τ
    by_cases q : In N τ
    · obtain ⟨t, h1, h2⟩ := K.nm.col_of y q
      exact ⟨(t : ZMod _), fun _ => by rw [val t h1]; exact h2⟩
    · exact ⟨0, fun k => absurd k q⟩
  choose J hJ using idx
  have Ju : ∀ (t : ZMod (N + Fintype.card Λ + 100 + 1)) (τ : ℕ ⊕ Λ), In N τ → col N (XF (ξ y)) t.val = cv (ξ y) τ → t = J τ := by
    intro t τ h1 h2
    apply ZMod.val_injective
    exact col_inj hg (by rw [n]; exact ZMod.val_lt t) (by rw [n]; exact ZMod.val_lt _) (by rw [h2, hJ τ h1])
  have Jl : ∀ s t, In N s → In N t → (cv (ξ y) s < cv (ξ y) t ↔ (J s).val < (J t).val) := by
    intro s t h1 h2
    rw [← hJ s h1, ← hJ t h2]
    exact col_lt_iff hg (by rw [n]; exact ZMod.val_lt _) (by rw [n]; exact ZMod.val_lt _)
  have rimc : ∀ i τ, ∀ z : ℕ, (C y i).F (cv (ξ y) τ) z = 0 → In N τ ∧ z < M := by
    intro i τ z e
    constructor
    · rcases τ with m | b
      · show m ≤ N + 100
        by_contra k
        have := S0.I1 i (m : ℝ) z (Or.inl (by exact_mod_cast (by omega : N ≤ m)))
        rw [show cv (ξ y) (.inl m) = (m : ℝ) from rfl] at e
        rw [e] at this; exact lt_irrefl _ this
      · trivial
    · by_contra k
      have := S0.I1 i (cv (ξ y) τ) z (Or.inr (by exact_mod_cast (not_lt.1 k)))
      rw [e] at this; exact lt_irrefl _ this
  suffices Q : ∃ y', ∀ b, (Sum.elim (fun m : ℕ => if m ≤ N + 100 then a (J (.inl m)) else pt (m : ℝ)) (fun b => a (J (.inr b))) : ℕ ⊕ Λ → ℝ × ℝ) (.inr b) = pt (ξ y' b) by
    obtain ⟨y', hy'⟩ := Q
    refine ⟨y', fun t => ?_⟩
    obtain ⟨τ, i, e1, e2⟩ := K.nm.col_tau y y' (ZMod.val_lt t)
    rw [e2, Ju t τ i e1]
    rcases τ with m | b
    · exact ha _ m (hJ _ i)
    · exact hy' b
  refine K.rigid y _ ?_ ?_ ?_
  · intro m hm
    show (if m ≤ N + 100 then a (J (.inl m)) else pt (m : ℝ)) = _
    rw [ite_eq_left hm]
    exact ha _ m (hJ _ hm)
  · -- the order
    have eB : ∀ τ, In N τ → (Sum.elim (fun m : ℕ => if m ≤ N + 100 then a (J (.inl m)) else pt (m : ℝ)) (fun b => a (J (.inr b))) τ) = a (J τ) := by
      intro τ i
      rcases τ with m | b
      · show (if m ≤ N + 100 then a (J (.inl m)) else pt (m : ℝ)) = _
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
      obtain ⟨σ, i, e⟩ := K.nm.col_name y (ZMod.val_lt (J s + 1))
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
      have Jinj : ∀ s', In N s' → J r = J s' → r = s' := fun s' h1 e => K.nm.cv_inj y (by rw [← hJ r i, ← hJ s' h1, e])
      rcases (hh _).2.1 q.symm with q | q
      · exact n1 (Jinj s h1 q)
      · exact n2 (Jinj t h2 (q.trans succ.symm))
  · -- the caps
    intro i
    obtain ⟨f, g, hfg⟩ := hc i
    refine ⟨f, g, ?_, ?_⟩
    · intro τ z e
      obtain ⟨i1, i2⟩ := rimc i τ z e
      have zz : z < mm M := by simp only [mm]; omega
      have F0 : (C y i).F (col N (XF (ξ y)) (J τ).val) (((z : ℕ) : ZMod (mm M)).val : ℝ) = 0 := by rw [rval z zz, hJ τ i1]; exact e
      have q := (hfg (J τ) (z : ZMod (mm M)) (rim_okW S0 hX (W y) (.inl i) F0)).2.2 F0
      rw [rval z zz] at q
      rcases τ with m | b
      · show PT4.Arith.aff f (if m ≤ N + 100 then a (J (.inl m)) else pt (m : ℝ)) + _ = 0
        rw [ite_eq_left (show m ≤ N + 100 from i1)]; exact q
      · exact q
    · intro z hz
      have zz : z < mm M := by simp only [mm]; omega
      by_cases k : ∃ t, okW N M (Fintype.card Λ) (XF (ξ y)) (C y) k0 b0 H t (z : ZMod (mm M)) ∧ (C y i).F (col N (XF (ξ y)) t.val) (z : ℝ) ≠ 0
      · obtain ⟨t, o, ne⟩ := k
        refine ⟨a t, fun e => ne ?_⟩
        have := (hfg t _ o).2.1 (by rw [rval z zz]; exact e)
        rwa [rval z zz] at this
      · exfalso
        have key : ∀ t : ZMod (N + Fintype.card Λ + 100 + 1), okW N M (Fintype.card Λ) (XF (ξ y)) (C y) k0 b0 H t (z : ZMod (mm M)) → (C y i).F (col N (XF (ξ y)) t.val) (z : ℝ) = 0 := fun t o => by_contra fun q => k ⟨t, o, q⟩
        obtain ⟨t1, o1, -, -⟩ := rowW S0 hX (W y) (z : ZMod (mm M)) 0 0
        obtain ⟨t2, o2, n2, -⟩ := rowW S0 hX (W y) (z : ZMod (mm M)) t1 t1
        obtain ⟨t3, o3, n3, n4⟩ := rowW S0 hX (W y) (z : ZMod (mm M)) t1 t2
        have e1 := key t1 o1; have e2 := key t2 o2; have e3 := key t3 o3
        have cne : ∀ t t' : ZMod (N + Fintype.card Λ + 100 + 1), t ≠ t' → col N (XF (ξ y)) t.val - col N (XF (ξ y)) t'.val ≠ 0 := by
          intro t t' q e
          exact q (ZMod.val_injective _ (col_inj hg (by rw [n]; exact ZMod.val_lt t) (by rw [n]; exact ZMod.val_lt t') (sub_eq_zero.1 e)))
        have la := (S0.ell i).1
        simp only [Ell.F] at e1 e2 e3
        have a12 := cne _ _ n2; have a13 := cne _ _ n3; have a23 := cne _ _ n4
        have s1 : (col N (XF (ξ y)) t2.val - col N (XF (ξ y)) t1.val) * (col N (XF (ξ y)) t2.val + col N (XF (ξ y)) t1.val - 2 * (C y i).c) = 0 := by
          have : (C y i).la * ((col N (XF (ξ y)) t2.val - col N (XF (ξ y)) t1.val) * (col N (XF (ξ y)) t2.val + col N (XF (ξ y)) t1.val - 2 * (C y i).c)) = 0 := by linear_combination e2 - e1
          exact (mul_eq_zero.1 this).resolve_left la.ne'
        have s2 : (col N (XF (ξ y)) t3.val - col N (XF (ξ y)) t1.val) * (col N (XF (ξ y)) t3.val + col N (XF (ξ y)) t1.val - 2 * (C y i).c) = 0 := by
          have : (C y i).la * ((col N (XF (ξ y)) t3.val - col N (XF (ξ y)) t1.val) * (col N (XF (ξ y)) t3.val + col N (XF (ξ y)) t1.val - 2 * (C y i).c)) = 0 := by linear_combination e3 - e1
          exact (mul_eq_zero.1 this).resolve_left la.ne'
        have s1' := (mul_eq_zero.1 s1).resolve_left a12
        have s2' := (mul_eq_zero.1 s2).resolve_left a13
        exact a23 (by linarith)

section

variable {V : Type} [AddCommGroup V] [Module ℝ V] {v : ZMod (N + Fintype.card Λ + 100 + 1) → V} {u : ZMod (mm M) → V} {w : ι ⊕ {d : Ix0 // d.Ok N M (Fintype.card Λ)} → V}
  {G : ZMod (N + Fintype.card Λ + 100 + 1) → ZMod (mm M) → Dual ℝ V}

/-- THE POINT y', for a family with the properties `Core`: if the integer vertices of A' and all vertices of B' are at their places pt(k), then A' is the polygon of the columns of a point y' -/
theorem arith_core [FiniteDimensional ℝ V] (K : Core N M pl ξ C) (W : ∀ y, WinOk N M (Fintype.card Λ) (XF (ξ y)) (C y) k0 b0 H) (y : Y) (hT : Tab (HB N M ξ C k0 b0 H y) v u w G)
    {a : ZMod (N + Fintype.card Λ + 100 + 1) → ℝ × ℝ} {b : ZMod (mm M) → ℝ × ℝ} {Φ : V ≃ₗ[ℝ] (Fin 5 → ℝ)} (P : Pres (HB N M ξ C k0 b0 H y) G a b Φ)
    (ha : ∀ t, ∀ k : ℕ, col N (XF (ξ y)) t.val = k → a t = pt (k : ℝ)) (hb : ∀ r, b r = pt (r.val : ℝ)) : ∃ y', ∀ t, a t = pt (col N (XF (ξ y')) t.val) := by
  have g := goodW (K.sys y) (K.nm.card y) (W y)
  choose! k hk using P.val
  refine rgW K W y a P.pa ha fun i => ⟨![Φ (w (.inl i)) 0, Φ (w (.inl i)) 1, Φ (w (.inl i)) 2], ![0, Φ (w (.inl i)) 3, Φ (w (.inl i)) 4], fun t r o => ?_⟩
  have T0 := reduction_caps (hT.side g) hk (.inl i) t r o
  rw [hb] at T0
  have e2 : PT4.Arith.aff ![Φ (w (.inl i)) 0, Φ (w (.inl i)) 1, Φ (w (.inl i)) 2] (a t) + PT4.Arith.aff ![0, Φ (w (.inl i)) 3, Φ (w (.inl i)) 4] (pt (r.val : ℝ)) = T (a t) (pt (r.val : ℝ)) (Φ (w (.inl i))) := by
    simp only [T, PT4.Arith.aff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have rm : (HB N M ξ C k0 b0 H y).rim (.inl i) t r ↔ (C y i).F (col N (XF (ξ y)) t.val) (r.val : ℝ) = 0 := by
    unfold Base.rim; rw [pcap]; exact ⟨fun q => q.1, fun q => ⟨q, o⟩⟩
  rw [e2]; exact ⟨T0.1, T0.2.trans rm⟩

end

/-! ## The linking caps -/
/-- the function (x - m)² + (z - b₀)² - 4 on the base -/
def lkf (m b0 : ℕ) : F5 := ![(m : ℝ) ^ 2 + (b0 : ℝ) ^ 2 - 4, -2 * m, 1, -2 * b0, 1]

/-- the linking cap l_{m,j} with the values (x - m)² + (z - b₀)² - 4 + 3 s_j -/
noncomputable def lk {r : ℕ} (m b0 : ℕ) (j : Fin r) : FF r := (lkf m b0, (3 : ℝ) • Pi.single j 1)

/-- CONDITION (C2) OF THE PAPER for one point y: for each j there are two integers m ≠ m' with the linking caps in U, such that the pairs of the cells (m ± 2, b₀), (m, b₀ ± 2) with all J that do not contain j and of the cells (m ± 1, b₀), (m, b₀ ± 1) with all J that contain j are valid -/
def C2W {Λu : Type} {r : ℕ} (N M : ℕ) (ξ : Y → Λ → ℝ) (C : Y → ι → Ell) (k0 b0 H : ℕ) (L : Λu → FF r) (y : Y) : Prop :=
  ∀ j : Fin r, ∃ m m' : ℕ, m ≠ m' ∧ ∀ q, q = m ∨ q = m' → 2 ≤ q ∧ q + 2 ≤ N + 100 ∧ (∃ i, L i = lk q b0 j) ∧ ∀ t c S,
    ((j ∉ S → ((col N (XF (ξ y)) t.val = q + 2 ∨ col N (XF (ξ y)) t.val = q - 2) ∧ c.val = b0) ∨ (col N (XF (ξ y)) t.val = q ∧ (c.val = b0 + 2 ∨ c.val + 2 = b0)) → (HB N M ξ C k0 b0 H y).valid L t c S) ∧
     (j ∈ S → ((col N (XF (ξ y)) t.val = q + 1 ∨ col N (XF (ξ y)) t.val = q - 1) ∧ c.val = b0) ∨ (col N (XF (ξ y)) t.val = q ∧ (c.val = b0 + 1 ∨ c.val + 1 = b0)) → (HB N M ξ C k0 b0 H y).valid L t c S))

/-- a function of the base that is zero at the four points (m ± ρ, b), (m, b ± ρ) is a multiple of the circle through them -/
theorem four_circ {m b ρ : ℝ} (hρ : ρ ≠ 0) (g : F5) (h1 : g 0 + g 1 * (m + ρ) + g 2 * (m + ρ) ^ 2 + g 3 * b + g 4 * b ^ 2 = 0) (h2 : g 0 + g 1 * (m - ρ) + g 2 * (m - ρ) ^ 2 + g 3 * b + g 4 * b ^ 2 = 0)
    (h3 : g 0 + g 1 * m + g 2 * m ^ 2 + g 3 * (b + ρ) + g 4 * (b + ρ) ^ 2 = 0) (h4 : g 0 + g 1 * m + g 2 * m ^ 2 + g 3 * (b - ρ) + g 4 * (b - ρ) ^ 2 = 0) :
    g = g 2 • ![m ^ 2 + b ^ 2 - ρ ^ 2, -2 * m, 1, -2 * b, 1] := by
  have e1 : g 1 = -2 * m * g 2 := by
    have : ρ * (g 1 + 2 * m * g 2) = 0 := by linear_combination (h1 - h2) / 2
    linarith [(mul_eq_zero.1 this).resolve_left hρ]
  have e3 : g 3 = -2 * b * g 4 := by
    have : ρ * (g 3 + 2 * b * g 4) = 0 := by linear_combination (h3 - h4) / 2
    linarith [(mul_eq_zero.1 this).resolve_left hρ]
  have e4 : g 4 = g 2 := by
    have : ρ ^ 2 * (g 4 - g 2) = 0 := by linear_combination (h3 + h4 - h1 - h2) / 2
    linarith [(mul_eq_zero.1 this).resolve_left (pow_ne_zero 2 hρ)]
  have e0 : g 0 = g 2 * (m ^ 2 + b ^ 2 - ρ ^ 2) := by
    rw [e1, e3, e4] at h1; linear_combination h1
  ext i
  fin_cases i
  · simpa using e0
  · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero]; rw [e1]; ring
  · simp
  · show g 3 = g 2 * (-2 * b); rw [e3, e4]; ring
  · show g 4 = g 2 * 1; rw [e4]; ring

/-- (C2) of the paper gives (C2) of the abstract lock -/
theorem c2_of (nm : Names N pl ξ) (hb : 2 ≤ b0) (hb1 : b0 + 2 < mm M) {Λu : Type} {r : ℕ} {L : Λu → FF r} {y : Y} (h : C2W N M ξ C k0 b0 H L y) : (HB N M ξ C k0 b0 H y).C2 L := by
  have cell : ∀ q : ℕ, q ≤ N + 100 → ∃ t : ZMod (N + Fintype.card Λ + 100 + 1), col N (XF (ξ y)) t.val = q := by
    intro q hq
    obtain ⟨t, h1, h2⟩ := nm.col_of y (τ := .inl q) hq
    exact ⟨(t : ZMod _), by rw [ZMod.val_cast_of_lt h1]; exact h2⟩
  have rw' : ∀ q : ℕ, q < mm M → ((q : ℕ) : ZMod (mm M)).val = q := fun q hq => ZMod.val_cast_of_lt hq
  have kn : ∀ (j : Fin r) (q : ℕ), 2 ≤ q → q + 2 ≤ N + 100 → (∀ t c S,
      ((j ∉ S → ((col N (XF (ξ y)) t.val = q + 2 ∨ col N (XF (ξ y)) t.val = q - 2) ∧ c.val = b0) ∨ (col N (XF (ξ y)) t.val = q ∧ (c.val = b0 + 2 ∨ c.val + 2 = b0)) → (HB N M ξ C k0 b0 H y).valid L t c S) ∧
       (j ∈ S → ((col N (XF (ξ y)) t.val = q + 1 ∨ col N (XF (ξ y)) t.val = q - 1) ∧ c.val = b0) ∨ (col N (XF (ξ y)) t.val = q ∧ (c.val = b0 + 1 ∨ c.val + 1 = b0)) → (HB N M ξ C k0 b0 H y).valid L t c S))) →
      (HB N M ξ C k0 b0 H y).Known L j (lkf q b0) 3 := by
    intro j q h1 h2 hv
    have ev : ∀ t c, (HB N M ξ C k0 b0 H y).A t c (lkf q b0) = (col N (XF (ξ y)) t.val - q) ^ 2 + ((c.val : ℝ) - b0) ^ 2 - 4 := fun t c => by rw [pA_eq]; simp [lkf]; ring
    have ev' : ∀ t c, (HB N M ξ C k0 b0 H y).A t c (lkf q b0 + (3 : ℝ) • one) = (col N (XF (ξ y)) t.val - q) ^ 2 + ((c.val : ℝ) - b0) ^ 2 - 1 := fun t c => by
      rw [map_add, ev, map_smul, pA_eq]; simp [one]; ring
    obtain ⟨t0, e0⟩ := cell q (by omega)
    constructor
    · intro g hg
      obtain ⟨t1, e1⟩ := cell (q + 2) (by omega)
      obtain ⟨t2, e2⟩ := cell (q - 2) (by omega)
      have e1 : col N (XF (ξ y)) t1.val = q + 2 := by rw [e1]; push_cast; ring
      have e2 : col N (XF (ξ y)) t2.val = q - 2 := by rw [e2, Nat.cast_sub h1]; norm_num
      have r0 := rw' b0 (by omega)
      have r1 := rw' (b0 + 2) (by omega)
      have r2 := rw' (b0 - 2) (by omega)
      have c2 : ((b0 - 2 : ℕ) : ℝ) = b0 - 2 := by rw [Nat.cast_sub hb]; norm_num
      refine ⟨g 2, (four_circ (m := q) (b := b0) (ρ := 2) two_ne_zero g ?_ ?_ ?_ ?_).trans (by unfold lkf; norm_num)⟩
      · have := hg t1 (b0 : ℕ) (by rw [ev, e1, r0]; ring) fun S hS => (hv t1 _ S).1 hS (.inl ⟨.inl e1, r0⟩)
        rwa [pA_eq, e1, r0] at this
      · have := hg t2 (b0 : ℕ) (by rw [ev, e2, r0]; ring) fun S hS => (hv t2 _ S).1 hS (.inl ⟨.inr e2, r0⟩)
        rwa [pA_eq, e2, r0] at this
      · have := hg t0 (b0 + 2 : ℕ) (by rw [ev, e0, r1]; push_cast; ring) fun S hS => (hv t0 _ S).1 hS (.inr ⟨e0, .inl r1⟩)
        rw [pA_eq, e0, r1] at this; push_cast at this; exact this
      · have := hg t0 (b0 - 2 : ℕ) (by rw [ev, e0, r2, c2]; ring) fun S hS => (hv t0 _ S).1 hS (.inr ⟨e0, .inr (by rw [r2]; omega)⟩)
        rwa [pA_eq, e0, r2, c2] at this
    · intro g hg
      obtain ⟨t1, e1⟩ := cell (q + 1) (by omega)
      obtain ⟨t2, e2⟩ := cell (q - 1) (by omega)
      have e1 : col N (XF (ξ y)) t1.val = q + 1 := by rw [e1]; push_cast; ring
      have e2 : col N (XF (ξ y)) t2.val = q - 1 := by rw [e2, Nat.cast_sub (by omega)]; norm_num
      have r0 := rw' b0 (by omega)
      have r1 := rw' (b0 + 1) (by omega)
      have r2 := rw' (b0 - 1) (by omega)
      have c2 : ((b0 - 1 : ℕ) : ℝ) = b0 - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
      refine ⟨g 2, (four_circ (m := q) (b := b0) (ρ := 1) one_ne_zero g ?_ ?_ ?_ ?_).trans ?_⟩
      · have := hg t1 (b0 : ℕ) (by rw [ev', e1, r0]; ring) fun S hS => (hv t1 _ S).2 hS (.inl ⟨.inl e1, r0⟩)
        rwa [pA_eq, e1, r0] at this
      · have := hg t2 (b0 : ℕ) (by rw [ev', e2, r0]; ring) fun S hS => (hv t2 _ S).2 hS (.inl ⟨.inr e2, r0⟩)
        rwa [pA_eq, e2, r0] at this
      · have := hg t0 (b0 + 1 : ℕ) (by rw [ev', e0, r1]; push_cast; ring) fun S hS => (hv t0 _ S).2 hS (.inr ⟨e0, .inl r1⟩)
        rw [pA_eq, e0, r1] at this; push_cast at this; exact this
      · have := hg t0 (b0 - 1 : ℕ) (by rw [ev', e0, r2, c2]; ring) fun S hS => (hv t0 _ S).2 hS (.inr ⟨e0, .inr (by rw [r2]; omega)⟩)
        rwa [pA_eq, e0, r2, c2] at this
      · congr 1
        ext i
        fin_cases i <;> simp [lkf, one]
        ring
  intro j
  obtain ⟨m, m', ne, hq⟩ := h j
  obtain ⟨m1, m2, ⟨i, hi⟩, m4⟩ := hq m (.inl rfl)
  obtain ⟨m1', m2', ⟨i', hi'⟩, m4'⟩ := hq m' (.inr rfl)
  refine ⟨i, i', lkf m b0, lkf m' b0, 3, 3, hi, hi', by norm_num, by norm_num, ?_, kn j m m1 m2 m4, kn j m' m1' m2' m4'⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc
  have e0 := congrFun hc 0
  have e1 := congrFun hc 1
  have e2 := congrFun hc 2
  simp [one, lkf] at e0 e1 e2
  have ne' : (m : ℝ) - m' ≠ 0 := sub_ne_zero.2 (by exact_mod_cast ne)
  have c1 : c 1 = 0 := by
    have : c 1 * ((m : ℝ) - m') = 0 := by linear_combination -e1 / 2 - (m' : ℝ) * e2
    exact (mul_eq_zero.1 this).resolve_right ne'
  have c2 : c 2 = 0 := by rw [c1] at e2; linarith
  have c0 : c 0 = 0 := by rw [c1, c2] at e0; linarith
  intro i; fin_cases i <;> assumption

/-! ## The lock -/
/-- THE LOCK, for a family with the properties `Core`: a host system of the point y belongs to a point y' and one linear bijection -/
theorem lock_core (K : Core N M pl ξ C) (W : ∀ y, WinOk N M (Fintype.card Λ) (XF (ξ y)) (C y) k0 b0 H) (hb : 2 ≤ b0) {Λu : Type} {r : ℕ} (L : Y → Λu → FF r)
    (c1 : ∀ y, (HB N M ξ C k0 b0 H y).C1 (L y)) (c2 : ∀ y, C2W N M ξ C k0 b0 H (L y) y)
    (hv : ∀ y y' t c S, (HB N M ξ C k0 b0 H y).valid (L y) t c S → (HB N M ξ C k0 b0 H y').valid (L y') t c S)
    (hz : ∀ y y' t c S, (HB N M ξ C k0 b0 H y).valid (L y) t c S → ∀ i, TL ((HB N M ξ C k0 b0 H y).A t c) S (L y i) = 0 → TL ((HB N M ξ C k0 b0 H y').A t c) S (L y' i) = 0)
    (y : Y) {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {x : Ix (N + Fintype.card Λ + 100 + 1) (mm M) (ι ⊕ {d : Ix0 // d.Ok N M (Fintype.card Λ)}) r Λu → E}
    {F : ZMod (N + Fintype.card Λ + 100 + 1) → ZMod (mm M) → Finset (Fin r) → Dual ℝ E} (hS : (HB N M ξ C k0 b0 H y).GSys (L y) x F) :
    ∃ (y' : Y) (Φ : FF r ≃ₗ[ℝ] E), (∀ i, (∀ a, i ≠ .l a) → ∃ k : ℝ, 0 < k ∧ Φ ((HB N M ξ C k0 b0 H y').vec (L y') i) = k • x i) ∧
      ∀ t c S, (HB N M ξ C k0 b0 H y).valid (L y) t c S → ∃ k : ℝ, 0 < k ∧ ∀ e, F t c S (Φ e) = k * TL ((HB N M ξ C k0 b0 H y').A t c) S e := by
  have g := fun y => goodW (K.sys y) (K.nm.card y) (W y)
  have : NeZero (mm M) := ⟨by simp only [mm]; omega⟩
  -- a host system of y is one of each y'
  have hS' : ∀ y', (HB N M ξ C k0 b0 H y').GSys (L y') x F := fun y' => ⟨hS.dim, fun t c S o i => by
    have o' := hv y' y t c S o
    refine ⟨(hS.sg t c S o' i).1, (hS.sg t c S o' i).2.trans ?_⟩
    rcases i with i | i | k | j | j | i <;> simp only [Base.vec]
    · rw [TL_base, TL_base, ((g y).av t c i).2, ((g y').av t c i).2]
    · rw [TL_base, TL_base, ((g y).au t c i).2, ((g y').au t c i).2]
    · rw [TL_base, TL_base]; exact cap_same K y y' k t c
    · rw [TL_pp, TL_pp]
    · rw [TL_qq ((g y).one t c), TL_qq ((g y').one t c)]
    · exact ⟨hz y y' t c S o' i, hz y' y t c S o i⟩⟩
  obtain ⟨hd, m1, m2, m3⟩ := plane (g y) (c1 y) hS
  have hT : Tab (HB N M ξ C k0 b0 H y) (V := Mx x) (fun i => ⟨x (.v i), m1 i⟩) (fun i => ⟨x (.u i), m2 i⟩) (fun k => ⟨x (.cap k), m3 k⟩) (fun t c => (F t c ∅).comp (Mx x).subtype) := by
    refine ⟨fun t c o i => ?_, fun t c o i => ?_, fun t c o i => ?_⟩
    · have := hS.sg t c ∅ (ok_valid (g y) (c1 y) o ∅) (.v i); rwa [Base.vec, TL_base] at this
    · have := hS.sg t c ∅ (ok_valid (g y) (c1 y) o ∅) (.u i); rwa [Base.vec, TL_base] at this
    · have := hS.sg t c ∅ (ok_valid (g y) (c1 y) o ∅) (.cap i); rwa [Base.vec, TL_base] at this
  obtain ⟨a₀, Ψ, ⟨y', hy'⟩, hk⟩ := compW (K.sys y) (K.nm.card y) (W y) hd hT (fun a => ∃ y', ∀ t, a t = pt (col N (XF (ξ y')) t.val)) (rgW K W y)
  have rf : RigFor (HB N M ξ C k0 b0 H y') x F := ⟨Ψ.symm, fun t c o => by
    obtain ⟨k, k0', h⟩ := hk t c ((okW_same K (W y).hk y y' t c).2 o)
    refine ⟨k, k0', fun e => ?_⟩
    have := h (Ψ.symm e)
    rw [LinearEquiv.apply_symm_apply, hy'] at this
    exact this⟩
  have hb1 : b0 + 2 < mm M := by have := (W y).hb; simp only [mm]; omega
  obtain ⟨Φ, h1, h2⟩ := PT4.Dim.K.host (g y') (c1 y') (c2_of K.nm hb hb1 (c2 y')) (hS' y') rf
  exact ⟨y', Φ, h1, fun t c S o => h2 t c S (hv y y' t c S o)⟩

end

end PaperM
