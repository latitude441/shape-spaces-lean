/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.SymmetryExactAnyDim.Hosts
public import Library.FacetFamilyDim.State
public import Library.FacetLists.Two
public import Library.Restriction.Defs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

The polytopes W(y) with the group G, the exact class space, in every dimension.
(`glue_endS`) then gives the lattice and the state. (`state_Q`, continuity) |Q| >= 2 and the graph is connected, so some edge has its ends in two orbits; there the slopes 0, 1/2, 1 are in the list, and the cross ratios with a further slope are quotients of polynomials in the coordinates of the realization. This gives ze(a^(-1) y), so y.

Notes on the statements. Every realization; no nearness. No statement here about other automorphisms of the lattice. No cited theorem.

=== STATEMENTS
* state_Q : `state_P` for states q y with names y
-/

/-! # Symmetry exact any dim: assembly

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Syd

open PT4.Dm PT4.Dm.Ct PT4.Fp PT4.Fdm PT4Fin

open PT4.Du (Eqv Cht)

open PT4.Fa (Reg.one Reg.zero Reg.dot qr)

/-! ## The state from the coordinates -/
/-- `state_P` for states q y with names y -/
theorem state_Q {D : ℕ} {ι φ μ : Type} [Fintype ι] [Fintype φ] [Fintype μ] {K : Type} {q : K → μ → ℝ} (qi : Function.Injective q) {X : Type} {Pr : (X → ℝ) → Prop} (hP : PT4.Topo.Alg Pr) {x : K → ι → EV (D + 2)} {h : K → φ → EV (D + 2)} (P : ∀ j, Pol (x j) (h j))
    (tab : ∀ j j' F i, h j F ⬝ᵥ x j i = 0 ↔ h j' F ⬝ᵥ x j' i = 0)
    {W : X → ι → EV (D + 2)} (Wc : ∀ i a, Pr fun z => W z i a) {st : X → K} {g : X → EV (D + 2) ≃ₗ[ℝ] EV (D + 2)} {k : X → ι → ℝ} (hW : ∀ z i, 0 < k z i ∧ W z i = k z i • g z (x (st z) i))
    (F : Fin D → φ) (R : Fin 3 ⊕ μ → φ) {α : Fin 3 ⊕ μ → Fin D → ℝ} {e c : ℝ} {S t : EV (D + 2)} (e0 : 0 < e) (c0 : 0 < c)
    (hR : ∀ y r, h y (R r) = PT4.Fdm.EcR α e c (q y) (fun i => h y (F i)) S t r)
    (tk : ∀ y z, (∀ i, h y (F i) ⬝ᵥ z = 0) → S ⬝ᵥ z = 0 → t ⬝ᵥ z = 0 → z = 0) (m : μ) : Pr fun z => q (st z) m := by
  let K' : Set (μ → ℝ) := Set.range q
  choose b hb using fun k : K' => k.2
  have hb' : ∀ y, b ⟨q y, y, rfl⟩ = y := fun y => qi (hb _)
  exact state_P (K := K') hP (x := fun k => x (b k)) (h := fun k => h (b k)) (fun k => P _) (fun k k' => tab _ _) Wc (st := fun z => ⟨q (st z), st z, rfl⟩) (g := g) (k := k)
    (fun z i => by simp only [hb']; exact hW z i) F R (α := α) (e := fun _ => e) (c := fun _ => c) (S := fun _ => S) (t := fun _ => t) (fun _ => e0) (fun _ => c0)
    (fun k r => by rw [hR, hb]) (fun k z => tk _ z) m

/-- names of the vertices -/
theorem comb_re {V κ : Type} {d : ℕ} (v : V → Fin d → ℝ) (W : κ → Fin d → ℝ) (σ : V ≃ κ) : PU6.IsCombIso v W σ ↔ PU6.IsCombIso v (fun i => W (σ i)) (Equiv.refl V) := by
  have h : ∀ S : Set V, PU6.IsFace (fun i => W (σ i)) S ↔ PU6.IsFace W (σ '' S) := fun S => by
    rw [PT4.G.face_iff, PT4.G.face_iff]
    refine exists_congr fun φ => and_congr ⟨fun h k => ?_, fun h i => h (σ i)⟩ ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨i, rfl⟩ := σ.surjective k; exact h i
    · ext k; obtain ⟨i, rfl⟩ := σ.surjective k
      rw [σ.injective.mem_set_image, h]; rfl
    · ext i
      rw [← σ.injective.mem_set_image, h]; rfl
  exact forall_congr' fun S => by rw [h, Equiv.coe_refl, Set.image_id]

section

variable {D : ℕ} {N G Q ν K : Type} [Group G] [MulAction G N] [Fintype N] [Fintype G] [Fintype Q] [Fintype ν] {X : SCmb D N (G × Q)} (cc : ∀ g v i, X.c (sh g v) i = g • X.c v i)
  {H : N → EV (D + 2)} {s : EV (D + 2)} {u : G × Q → EV (D + 2)} (R : SRl X H s u) {T : G → EV (D + 2) ≃ₗ[ℝ] EV (D + 2)} (hH : ∀ g n y, H (g • n) ⬝ᵥ T g y = H n ⬝ᵥ y) (hs : ∀ g y, s ⬝ᵥ T g y = s ⬝ᵥ y)
  [MulAction G K] {ze : K → ν → ℝ} (zb : ∀ y j, |ze y j| ≤ 1) (zi : Function.Injective ze) (nf : ∀ g v i, sh g v = X.fl v i → ∀ y : K, g • y ≠ y)
  {δ ep ka : ℝ} {τ : Fin (D + 1) → (Fin 3 ⊕ Mu ν) → Fin D → ℝ} (SM : Sml X H s u δ ep ka) (hT : ∀ a, Fdm.TabR δ (τ a)) (tr : ∀ a, Trip trS (τ a))
  {U : Q → Type} [∀ q, Nonempty (U q)] {x : ∀ v : G × Q, K → U v.2 → EV (D + 2)} (xe : ∀ g v y (w : U v.2), x (sh g v) (g • y) w = T g (x v y w))

include cc R hH hs zb zi nf SM hT tr xe in
theorem geoS [Nonempty Q] [∀ q, Fintype (U q)] (hD : 0 < D) : GeoS (fun y => FS X H s u τ ep ka (slp X ze y)) (fun _ v => cap X H s ep v) (rS X) (fun v v' => ∃ i, v' = X.fl v i) x where
  ln := fun j => ⟨s, fun y y0 hy => R.pos (fun n => hy (.inl n)) y0⟩
  cov := by
    rintro (n | ⟨⟨_, v, i, rfl⟩, r⟩)
    · obtain ⟨v, i, rfl⟩ := X.cov n; exact ⟨v, .inl i, rfl⟩
    · exact ⟨v, .inr (i, r), rfl⟩
  k1 := fun j => k1S R SM hT (slp_odd j) fun v i r => slo_abs ze zb j _ _ r
  far := fun j v y y0 h1 h2 => farS R SM hT (slp_odd j) (fun v i r => slo_abs ze zb j _ _ r) v y y0 h1 h2
  frame := by
    rintro v _ ⟨i, rfl⟩ j j' Θ h
    have m1 : ∀ k, ∃ c : ℝ, 0 < c ∧ ∀ z, H (X.c v (Fin.succAbove i k)) ⬝ᵥ Θ z = c * (H (X.c v (Fin.succAbove i k)) ⬝ᵥ z) := fun k =>
      h (.inl (i.succAbove k)) (.inl (i.succAbove k)) (congrArg Sum.inl (X.f1 v i _ (Fin.succAbove_ne _ _)).symm)
    have m2 : ∀ r, ∃ c : ℝ, 0 < c ∧ ∀ z, cut X H s u τ ep ka (slp X ze j') v i r ⬝ᵥ Θ z = c * (cut X H s u τ ep ka (slp X ze j) v i r ⬝ᵥ z) := fun r => by
      obtain ⟨c, c0, hc⟩ := h (.inr (i, r)) (.inr (i, r)) (congrArg (fun e => Sum.inr (e, r)) (X.eg_fl v i).symm)
      refine ⟨c, c0, fun z => ?_⟩
      have := hc z
      rwa [show rS X v (.inr (i, r)) = .inr (X.eg v i, r) from rfl, FS_eg (slp_odd _), FS_eg (slp_odd _)] at this
    rcases frameS cc R hH hs zi nf hD SM.e0.ne' SM.k0.ne' tr v i j j' Θ m1 m2 with h | ⟨g, g1, rfl, c, -, hc⟩
    · exact .inl h
    · refine .inr ?_
      rw [← g1]
      let w : U v.2 := Classical.arbitrary _
      exact ⟨w, w, c, by rw [hc, xe]⟩
  con := X.con
  edge := ⟨(1, Classical.arbitrary Q), _, ⟨0, by omega⟩, rfl⟩
  irr := by rintro v _ ⟨i, rfl⟩ h; exact X.fne v i h.symm

omit [Fintype N] in
/-- an edge between two orbits -/
theorem free_ex (X : SCmb D N (G × Q)) [Nontrivial Q] : ∃ v i, sg v.2 (X.fl v i).2 = 1 := by
  have h1 : ∃ v i, v.2 ≠ (X.fl v i).2 := by
    by_contra hc
    push Not at hc
    obtain ⟨q, q', hq⟩ := exists_pair_ne Q
    refine hq ?_
    have : ∀ w, Relation.ReflTransGen (fun v w => ∃ i, w = X.fl v i) ((1 : G), q) w → w.2 = q := fun w h => by
      induction h with
      | refl => rfl
      | tail _ e ih => obtain ⟨i, rfl⟩ := e; rw [← hc, ih]
    exact (this ((1 : G), q') (X.con _ _)).symm
  obtain ⟨v, i, h⟩ := h1
  have h2 : sg v.2 (X.fl v i).2 ≠ 0 := fun e => h (sg_zero e)
  by_cases h3 : sg v.2 (X.fl v i).2 = 1
  · exact ⟨v, i, h3⟩
  · refine ⟨X.fl v i, i, ?_⟩
    rw [X.ff, sg_neg]
    unfold sg at h2 h3 ⊢
    split_ifs at h2 h3 ⊢ <;> simp_all

end

theorem and_of {a : Prop} {b : Prop} (h : a) (h' : a → b) : a ∧ b := ⟨h, h' h⟩

/-! ## The affine chart -/
/-- (t, p) as a vector of R^(m+1) -/
def chE (m : ℕ) : Eh m ≃ₗ[ℝ] EV (m + 1) where
  toFun p := Fin.cons p.1 p.2
  invFun z := (z 0, Fin.tail z)
  map_add' a b := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  map_smul' c a := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  left_inv p := by simp
  right_inv z := by simp

theorem s0_dot {m : ℕ} (z : EV (m + 1)) : (Pi.single 0 1 : EV (m + 1)) ⬝ᵥ z = z 0 := by simp

end PT4.Syd
