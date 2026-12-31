/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetSteps.LockWindow

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
st_integers. The seven kinds of frame caps D, X, D', X', L₁, L₂, L₃ have the integer zeros of the table of the paper, and these are outer cells. For a cap w the vector w* is a sum f + g of affine functions with f(a_i) + g(b_j) = 0 at these cells, not the zero function. Neither f nor g is constant. The caps D and X give one number ρ with e_{i-1} + e_{i+1} = ρ e_i for e_i = a_{i+1} - a_i, the caps D', X' a number ρ' for B'. The caps L₁, L₂ in the same rows give ρ² = ρ + 2, so ρ = 2, and L₃ gives ρ' = 2. So a_k = a_0 + k e_0 + (k(k-1)/2)(e_1 - e_0), and the points a_0, a_1, a_2 are not on a line. In Lean: `Int.integer_points` (module Library.NumberFields.IntegerPoints) for the coordinates of a_k and b_k, with the caps in `layW`.

Definitions. `afM`: The affine map x ↦ p + x₁ u + x₂ v of the plane. `afE`: The affine bijection of the plane x ↦ p + x₁ u + x₂ v. `Tab`: a table for the base: vectors for the sides and caps, a form for each outer cell, with the signs and zeros of the base. `Pres`: TWO CONVEX POLYGONS PRESENT THE FORMS: a t and b r are the vertices of the polygons A' and B' in their cyclic order, Φ writes a vector of V as the sum of an affine function on the first plane and one on the second, and the form at the outer cell (t,r) is, up to a positive factor, the value at the pair of vertices (a t, b r).

=== STATEMENTS
* pres_ex : PART 1 OF THE LOCK: the two polygons A', B'
* layW : a frame cap with its integer zeros is a cap of the base, and these zeros are outer cells
* st_integers : STEP "INTEGER POINTS" (label st:integers): there are affine bijections of the two planes that take the vertex a_k of A' with the name of the integer column k to pt(k) = (k, k²), 0 ≤ k ≤ N + 100, and the vertex b_k of B' in the row k to pt(k), 0 ≤ k ≤ M + 100. Note: (1) The base is the paper's list of caps with any arithmetic caps `C` that satisfy (S0) and (S1) (`Sys0`) and are positive in the window (`WinOk`); only outer cells are used. (2) A' and B' enter by `Pres`: the convex polygons that part 1 of the lock gives; `pres_ex` proves that they exist, and the statement is for each such pair. (3) `N` is N₁, `N + 100` is ℓ₀, the last row is `M + 100`; `col N X t` is the column number t. No cited theorem, no table, one proof for all values.
* compW : The completion step with the window: planar data with a property Q
-/

/-! # Marked facet steps: lock integers

An extract: this file holds only a part of the declarations of a larger file. -/

open Module

namespace PaperM

open PT4.Dim (Base F5 FF Ix TL one)

open PT4.Dim.K (GoodK RigFor bv cbase cgood Mx plane)

open PT4.Red hiding val aff

open PT4.Arith hiding Layout Inc rim HasRim Exist layout exist form_val out known vec_ne vec_pos cap_pos off TL TL_apply middle ok1' ok2' ok_free row_free col_free connected

open PT4.Cls (VV EE gv okc Sys0 layout0 PG sv)

section aff

/-- the affine map x ↦ p + x₁ u + x₂ v of the plane -/
noncomputable def afM (p u v : ℝ × ℝ) : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) where
  toFun := PT4.Red.aff p u v
  linear := (LinearMap.fst ℝ ℝ ℝ).smulRight u + (LinearMap.snd ℝ ℝ ℝ).smulRight v
  map_vadd' x w := by
    refine Prod.ext ?_ ?_
    · simp [PT4.Red.aff]; ring
    · simp [PT4.Red.aff]; ring

/-- the affine bijection of the plane x ↦ p + x₁ u + x₂ v -/
noncomputable def afE (p u v : ℝ × ℝ) (hD : u.1 * v.2 - u.2 * v.1 ≠ 0) : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ) :=
  AffineEquiv.ofBijective (φ := afM p u v) ⟨fun _ _ e => PT4.Red.aff_inj hD e, fun y => PT4.Red.aff_surj hD y⟩

theorem afE_apply (p u v : ℝ × ℝ) (hD : u.1 * v.2 - u.2 * v.1 ≠ 0) (x : ℝ × ℝ) : afE p u v hD x = PT4.Red.aff p u v x := rfl

end aff

section

variable {ι : Type} {N M c : ℕ} {X : Finset ℝ} {C : ι → Ell} {k0 b0 H : ℕ}

variable {V : Type} [AddCommGroup V] [Module ℝ V]

/-- a table for the base: vectors for the sides and caps, a form for each outer cell, with the signs and zeros of the base -/
structure Tab {n m : ℕ} {κ : Type} (B : Base n m κ) (v : ZMod n → V) (u : ZMod m → V) (w : κ → V) (G : ZMod n → ZMod m → Dual ℝ V) : Prop where
  v0 : ∀ t r, B.ok t r → ∀ i, 0 ≤ G t r (v i) ∧ (G t r (v i) = 0 ↔ B.A t r (B.v i) = 0)
  u0 : ∀ t r, B.ok t r → ∀ i, 0 ≤ G t r (u i) ∧ (G t r (u i) = 0 ↔ B.A t r (B.u i) = 0)
  w0 : ∀ t r, B.ok t r → ∀ i, 0 ≤ G t r (w i) ∧ (G t r (w i) = 0 ↔ B.A t r (B.cap i) = 0)

/-- TWO CONVEX POLYGONS PRESENT THE FORMS: a t and b r are the vertices of the polygons A' and B' in their cyclic order, Φ writes a vector of V as the sum of an affine function on the first plane and one on the second, and the form at the
outer cell (t,r) is, up to a positive factor, the value at the pair of vertices (a t, b r) -/
structure Pres {n m : ℕ} {κ : Type} (B : Base n m κ) (G : ZMod n → ZMod m → Dual ℝ V) (a : ZMod n → ℝ × ℝ) (b : ZMod m → ℝ × ℝ) (Φ : V ≃ₗ[ℝ] (Fin 5 → ℝ)) : Prop where
  pa : Poly a
  pb : Poly b
  val : ∀ t r, B.ok t r → ∃ k : ℝ, 0 < k ∧ ∀ e, G t r e = k * T (a t) (b r) (Φ e)

variable {v : ZMod (N + c + 100 + 1) → V} {u : ZMod (mm M) → V} {w : ι ⊕ {d : Ix0 // d.Ok N M c} → V} {G : ZMod (N + c + 100 + 1) → ZMod (mm M) → Dual ℝ V}

theorem Tab.side {n m : ℕ} {κ : Type} {B : Base n m κ} (hB : GoodK B) {v : ZMod n → V} {u : ZMod m → V} {w : κ → V} {G : ZMod n → ZMod m → Dual ℝ V} (h : Tab B v u w G) : Side v u w G B.ok B.rim where
  fv t r o i := ⟨(h.v0 t r o i).1, (h.v0 t r o i).2.trans (hB.av t r i).2⟩
  fu t r o i := ⟨(h.u0 t r o i).1, (h.u0 t r o i).2.trans (hB.au t r i).2⟩
  fw t r o k := ⟨(h.w0 t r o k).1, (h.w0 t r o k).2.trans ⟨fun q => ⟨q, o⟩, fun q => q.1⟩⟩
  off := hB.off
  row := hB.row
  dom := hB.dom

theorem Tab.side' {n m : ℕ} {κ : Type} {B : Base n m κ} (hB : GoodK B) {v : ZMod n → V} {u : ZMod m → V} {w : κ → V} {G : ZMod n → ZMod m → Dual ℝ V} (h : Tab B v u w G) :
    Side u v w (fun r t => G t r) (fun r t => B.ok t r) (fun k r t => B.rim k t r) where
  fv r t o i := (h.side hB).fu t r o i
  fu r t o i := (h.side hB).fv t r o i
  fw r t o k := (h.side hB).fw t r o k
  off k := by obtain ⟨t, r, a, b⟩ := hB.off k; exact ⟨r, t, a, b⟩
  row := hB.col
  dom := hB.dom'

/-- PART 1 OF THE LOCK: the two polygons A', B' -/
theorem pres_ex [FiniteDimensional ℝ V] (S : Sys0 N M X C) (h : X.card = c) (W : WinOk N M c X C k0 b0 H) (hd : finrank ℝ V = 5) (hT : Tab (pbase N M c X C k0 b0 H) v u w G) : ∃ a b Φ, Pres (pbase N M c X C k0 b0 H) G a b Φ := by
  have g := goodW S h W
  have : NeZero (mm M) := ⟨by simp only [mm]; omega⟩
  obtain ⟨a, b, Φ, k, pa, pb, hk, -, -⟩ := reduction g.hn g.hm hd (hT.side g) (hT.side' g) g.conn
  exact ⟨a, b, Φ, pa, pb, fun t r o => ⟨k t r, hk t r o⟩⟩

/-- a frame cap with its integer zeros is a cap of the base, and these zeros are outer cells -/
theorem layW (S : Sys0 N M X C) (W : WinOk N M X.card X C k0 b0 H) {R : List (ℤ × ℤ)} (hR : ∀ a b : ℤ, (a, b) ∈ R → 0 ≤ a ∧ a ≤ N + 100 ∧ 0 ≤ b ∧ b ≤ M + 100) (h : PT4.Face.HasRim N M X R) :
    ∃ κ, Lay (pbase N M X.card X C k0 b0 H).ok (pbase N M X.card X C k0 b0 H).rim (puIota N X) (puIota' M) κ R := by
  have L := PT4.Face.J.layout (sysJ S)
  obtain ⟨d, hc⟩ := h
  refine ⟨.inr d, fun p hp => ?_⟩
  obtain ⟨a0, a1, b0', b1⟩ := hR p.1 p.2 hp
  have e : (EE N M X.card X C (.inr d)).F (col N X (puIota N X p.1).val) ((puIota' M p.2).val : ℝ) = 0 := by
    show (cap0 N M X d.1).F (col N X (puIota N X p.1).val) ((puIota' M p.2).val : ℝ) = 0
    rw [PT4.Face.puIotaCol L a0 a1, puIota'Val b0' b1]
    exact hc p hp
  have o := rim_okW S rfl W _ e
  exact ⟨o, (pcap _ _ _).trans e, o⟩

/-- STEP "INTEGER POINTS" (label st:integers): there are affine bijections of the two planes that take the vertex a_k of A' with the name of the integer column k to pt(k) = (k, k²), 0 ≤ k ≤ N + 100, and the vertex b_k of B' in the row k to pt(k), 0 ≤ k ≤ M + 100.
SOURCE. "There are affine bijections of the two planes that take a_k to pt(k) for 0 ≤ k ≤ ℓ₀ and b_k to pt(k) for 0 ≤ k ≤ M."
HAND PROOF. The seven kinds of frame caps D, X, D', X', L₁, L₂, L₃ have the integer zeros of the table of the paper, and these are outer cells. For a cap w the vector w* is a sum f + g of affine functions with f(a_i) + g(b_j) = 0 at these cells, not the zero function. Neither f nor g is constant.
The caps D and X give one number ρ with e_{i-1} + e_{i+1} = ρ e_i for e_i = a_{i+1} - a_i, the caps D', X' a number ρ' for B'. The caps L₁, L₂ in the same rows give ρ² = ρ + 2, so ρ = 2, and L₃ gives ρ' = 2. So a_k = a_0 + k e_0 + (k(k-1)/2)(e_1 - e_0), and the points a_0, a_1, a_2 are not on a line.
In Lean: `Int.integer_points` (module Library.NumberFields.IntegerPoints) for the coordinates of a_k and b_k, with the caps in `layW`.
FIDELITY. (1) The base is the paper's list of caps with any arithmetic caps `C` that satisfy (S0) and (S1) (`Sys0`) and are positive in the window (`WinOk`); only outer cells are used. (2) A' and B' enter by `Pres`: the convex polygons that part 1 of the lock gives; `pres_ex` proves that they exist, and the statement is for each such pair.
(3) `N` is N₁, `N + 100` is ℓ₀, the last row is `M + 100`; `col N X t` is the column number t. No cited theorem, no table, one proof for all values. -/
theorem st_integers [FiniteDimensional ℝ V] (S : Sys0 N M X C) (h : X.card = c) (W : WinOk N M c X C k0 b0 H) (hT : Tab (pbase N M c X C k0 b0 H) v u w G)
    {a : ZMod (N + c + 100 + 1) → ℝ × ℝ} {b : ZMod (mm M) → ℝ × ℝ} {Φ : V ≃ₗ[ℝ] (Fin 5 → ℝ)} (P : Pres (pbase N M c X C k0 b0 H) G a b Φ) :
    ∃ α β : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ), (∀ t, ∀ k : ℕ, col N X t.val = k → α (a t) = ((k : ℝ), (k : ℝ) ^ 2)) ∧ ∀ r, β (b r) = ((r.val : ℝ), (r.val : ℝ) ^ 2) := by
  have g := goodW S h W
  have L := PT4.Face.J.layout (sysJ S)
  subst h
  have hN2 : NeZero (mm M) := ⟨by simp only [mm]; omega⟩
  choose! k hk using P.val
  have cc : CapCond (pbase N M X.card X C k0 b0 H).ok (pbase N M X.card X C k0 b0 H).rim a b (fun i => Φ (w i)) := fun i t r o => reduction_caps (hT.side g) hk i t r o
  have cap : ∀ e R, Lay (pbase N M X.card X C k0 b0 H).ok (pbase N M X.card X C k0 b0 H).rim (puIota N X) (puIota' M) e R →
      Int.Cap (fun k => (a (puIota N X k)).1) (fun k => (a (puIota N X k)).2) (fun k => (b (puIota' M k)).1) (fun k => (b (puIota' M k)).2) R := fun e R hl => cap_of_lay cc g.off hl
  have inj : ∀ k l, 0 ≤ k → k ≤ (N : ℤ) + 100 → 0 ≤ l → l ≤ (N : ℤ) + 100 → puIota N X k = puIota N X l → k = l := fun k l k0 k1 l0 l1 e => by
    have hk := PT4.Face.puIotaCol L k0 k1
    have hl := PT4.Face.puIotaCol L l0 l1
    rw [e] at hk
    exact_mod_cast hk.symm.trans hl
  have inj' : ∀ k l, 0 ≤ k → k ≤ (M : ℤ) + 100 → 0 ≤ l → l ≤ (M : ℤ) + 100 → puIota' M k = puIota' M l → k = l := fun k l k0 k1 l0 l1 e => by
    have hk := puIota'Val (M1 := M) k0 k1
    have hl := puIota'Val (M1 := M) l0 l1
    rw [e] at hk
    exact_mod_cast hk.symm.trans hl
  have cp : ∀ {R}, (∀ a b : ℤ, (a, b) ∈ R → 0 ≤ a ∧ a ≤ N + 100 ∧ 0 ≤ b ∧ b ≤ M + 100) → PT4.Face.HasRim N M X R → _ := fun {R} hR hh => cap _ R (layW (k0 := k0) (b0 := b0) (H := H) S W hR hh).choose_spec
  obtain ⟨⟨px, py, ux, uy, wx, wy, dA, eA⟩, ⟨qx, qy, ux', uy', wx', wy', dB, eB⟩⟩ := Int.integer_points (N := (N : ℤ) + 100) (M := (M : ℤ) + 100) (by omega) (by omega)
    (nc_of_poly (by omega) P.pa inj) (nc_of_poly (by simp only [mm]; omega) P.pb inj')
    (fun i h1 h2 => by
      obtain ⟨j, j1, j2, hr⟩ := L.capD i h1 h2
      exact ⟨j, j1, j2, cp (fun a b hab => by simp only [Int.rimD, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) hr⟩)
    (fun i h1 h2 => by
      obtain ⟨j, j1, j2, hr⟩ := L.capX i h1 h2
      exact ⟨j, j1, j2, cp (fun a b hab => by simp only [Int.rimX, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) hr⟩)
    (fun j h1 h2 => by
      obtain ⟨i, i1, i2, hr⟩ := L.capD' j h1 h2
      exact ⟨i, i1, i2, cp (fun a b hab => by simp only [Int.rimD', List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) hr⟩)
    (fun j h1 h2 => by
      obtain ⟨i, i1, i2, hr⟩ := L.capX' j h1 h2
      exact ⟨i, i1, i2, cp (fun a b hab => by simp only [Int.rimX', List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) hr⟩)
    (c := (N : ℤ) + 40) (d := (N : ℤ) + 48) (c' := (M : ℤ) + 45) (c1 := (N : ℤ) + 47) (c1' := (M : ℤ) + 56)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (cp (fun a b hab => by simp only [Int.rimL1, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) L.capL1)
    (cp (fun a b hab => by simp only [Int.rimL2, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) L.capL2)
    (cp (fun a b hab => by simp only [Int.rimL3, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) L.capL3)
  refine ⟨(afE (px, py) (ux, uy) (wx, wy) dA).symm, (afE (qx, qy) (ux', uy') (wx', wy') dB).symm, fun t k e => ?_, fun r => ?_⟩
  · rw [AffineEquiv.symm_apply_eq, afE_apply]
    have hC : ∀ x ∈ X, x ≠ k := fun x hx e => (S.hX x hx).2.2 k (by exact_mod_cast e)
    have hk : k ≤ N + 100 := by
      rcases L.mem t.val (ZMod.val_lt t) with hX | ⟨k', hk', e'⟩
      · exact absurd e (hC _ hX)
      · rw [e] at e'; have : k = k' := by exact_mod_cast e'
        omega
    have et : puIota N X (k : ℤ) = t := by
      apply ZMod.val_injective
      exact PT4.Face.puColInj L (ZMod.val_lt _) (ZMod.val_lt t) ((PT4.Face.puIotaCol L (by positivity) (by exact_mod_cast hk)).trans (by rw [e]; simp))
    have e1 := eA (k : ℤ) (by positivity) (by exact_mod_cast hk)
    simp only [et, Int.cast_natCast] at e1
    exact Prod.ext (by simp only [PT4.Red.aff]; linarith [e1.1]) (by simp only [PT4.Red.aff]; linarith [e1.2])
  · rw [AffineEquiv.symm_apply_eq, afE_apply]
    have r1 : (r.val : ℤ) ≤ (M : ℤ) + 100 := by have := ZMod.val_lt r; simp only [mm] at this; omega
    have er : puIota' M (r.val : ℤ) = r := by
      show (((r.val : ℤ).toNat : ℕ) : ZMod (mm M)) = r
      rw [Int.toNat_natCast]
      exact ZMod.natCast_zmod_val r
    have e1 := eB (r.val : ℤ) (by positivity) r1
    simp only [er, Int.cast_natCast] at e1
    exact Prod.ext (by simp only [PT4.Red.aff]; linarith [e1.1]) (by simp only [PT4.Red.aff]; linarith [e1.2])

/-- the completion step with the window: planar data with a property Q -/
theorem compW [FiniteDimensional ℝ V] (S : Sys0 N M X C) (h : X.card = c) (W : WinOk N M c X C k0 b0 H) (hd : finrank ℝ V = 5) (hT : Tab (pbase N M c X C k0 b0 H) v u w G) (Q : (ZMod (N + c + 100 + 1) → ℝ × ℝ) → Prop)
    (rg : ∀ a : ZMod (N + c + 100 + 1) → ℝ × ℝ, Poly a → (∀ t, ∀ k : ℕ, col N X t.val = k → a t = pt (k : ℝ)) →
      (∀ i : ι, ∃ f g0 : Fin 3 → ℝ, ∀ t r, okW N M c X C k0 b0 H t r → 0 ≤ PT4.Arith.aff f (a t) + PT4.Arith.aff g0 (pt (r.val : ℝ)) ∧
        (PT4.Arith.aff f (a t) + PT4.Arith.aff g0 (pt (r.val : ℝ)) = 0 ↔ (C i).F (col N X t.val) (r.val : ℝ) = 0)) → Q a) :
    ∃ (a₀ : ZMod (N + c + 100 + 1) → ℝ × ℝ) (Ψ : V ≃ₗ[ℝ] F5), Q a₀ ∧ ∀ t r, okW N M c X C k0 b0 H t r → ∃ k : ℝ, 0 < k ∧ ∀ e, G t r e = k * T (a₀ t) (pt (r.val : ℝ)) (Ψ e) := by
  obtain ⟨a, b, Φ, P⟩ := pres_ex S h W hd hT
  obtain ⟨α, β, hα, hβ⟩ := st_integers S h W hT P
  -- an affine bijection is x ↦ p + x₁ u + x₂ v
  have form : ∀ γ : (ℝ × ℝ) ≃ᵃ[ℝ] (ℝ × ℝ), ∃ p u v : ℝ × ℝ, u.1 * v.2 - u.2 * v.1 ≠ 0 ∧ ∀ x, γ x = PT4.Red.aff p u v x := by
    intro γ
    have lin : ∀ x : ℝ × ℝ, γ x = PT4.Red.aff (γ 0) (γ.linear (1, 0)) (γ.linear (0, 1)) x := by
      intro x
      have e1 : γ x = γ.linear x + γ 0 := by
        have := γ.map_vadd 0 x
        simpa using this
      have e2 : x = x.1 • ((1, 0) : ℝ × ℝ) + x.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
      have e3 : γ.linear x = x.1 • γ.linear (1, 0) + x.2 • γ.linear (0, 1) := by
        conv_lhs => rw [e2]
        rw [map_add, map_smul, map_smul]
      rw [e1, e3]
      ext <;> simp [PT4.Red.aff] <;> ring
    refine ⟨_, _, _, fun e => ?_, lin⟩
    set u1 := γ.linear (1, 0)
    set v1 := γ.linear (0, 1)
    have z : ∀ x y : ℝ, γ.linear (x, y) = 0 → x = 0 ∧ y = 0 := fun x y q => by
      have := γ.linear.injective (q.trans (map_zero γ.linear).symm)
      simpa using this
    have s : ∀ x y : ℝ, γ.linear (x, y) = x • u1 + y • v1 := fun x y => by
      rw [← map_smul, ← map_smul, ← map_add]; congr 1; ext <;> simp
    have a1 := z v1.1 (-u1.1) (by rw [s]; ext <;> simp <;> linarith)
    have a2 := z v1.2 (-u1.2) (by rw [s]; ext <;> simp <;> linarith)
    have := z 1 0 (by rw [s]; ext <;> simp <;> linarith [a1.2, a2.2])
    exact one_ne_zero this.1
  obtain ⟨p, u1, v1, dA, fA⟩ := form α.symm
  obtain ⟨q, u2, v2, dB, fB⟩ := form β.symm
  have g := goodW S h W
  choose! k hk using P.val
  have : NeZero (mm M) := ⟨by simp only [mm]; omega⟩
  have ha : ∀ t, a t = PT4.Red.aff p u1 v1 (α (a t)) := fun t => by rw [← fA, AffineEquiv.symm_apply_apply]
  have hb : ∀ r, b r = PT4.Red.aff q u2 v2 (pt (r.val : ℝ)) := fun r => by rw [← fB]; exact ((AffineEquiv.symm_apply_eq β).2 (hβ r).symm).symm
  let Ψ : V ≃ₗ[ℝ] F5 := Φ.trans (Ge (p := p) (u := u1) (v := v1) (q := q) (u' := u2) (v' := v2) dA dB)
  have hΨ : ∀ e, Ψ e = Gf p u1 v1 q u2 v2 (Φ e) := fun e => by simp only [Ψ, LinearEquiv.trans_apply, Ge, LinearEquiv.ofBijective_apply]; rfl
  have key : ∀ t r e, T (α (a t)) (pt (r.val : ℝ)) (Ψ e) = T (a t) (b r) (Φ e) := fun t r e => by rw [hΨ, ← T_aff, ← ha, ← hb]
  refine ⟨fun t => α (a t), Ψ, rg _ (poly_aff ha P.pa) (fun t k e => hα t k e) fun i => ?_, fun t r o => ⟨k t r, (hk t r o).1, fun e => by rw [key]; exact (hk t r o).2 e⟩⟩
  refine ⟨![Ψ (w (.inl i)) 0, Ψ (w (.inl i)) 1, Ψ (w (.inl i)) 2], ![0, Ψ (w (.inl i)) 3, Ψ (w (.inl i)) 4], fun t r o => ?_⟩
  have T0 := reduction_caps (hT.side g) hk (.inl i) t r o
  rw [← key] at T0
  have e2 : PT4.Arith.aff ![Ψ (w (.inl i)) 0, Ψ (w (.inl i)) 1, Ψ (w (.inl i)) 2] (α (a t)) + PT4.Arith.aff ![0, Ψ (w (.inl i)) 3, Ψ (w (.inl i)) 4] (pt (r.val : ℝ)) = T (α (a t)) (pt (r.val : ℝ)) (Ψ (w (.inl i))) := by
    simp only [T, PT4.Arith.aff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have rm : (pbase N M c X C k0 b0 H).rim (.inl i) t r ↔ (C i).F (col N X t.val) (r.val : ℝ) = 0 := by
    unfold Base.rim; rw [pcap]; exact ⟨fun q => q.1, fun q => ⟨q, o⟩⟩
  rw [e2]; exact ⟨T0.1, T0.2.trans rm⟩

end

end PaperM
