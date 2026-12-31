/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetEveryDimension.Open
public import Library.FacetEveryDimension.Apart

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

`OneWin`: near each star with the strict conditions there is an open set of thin stars, near each of which ALL stars have one window lattice.
(1) `li_const`: arbitrarily near (P0, G0) the set of the independent subsets of the window list of P' + c(P') h0 and G is constant near a point; G may be taken rational there, and the same holds for all P' near. (2) At P1 = P1' + c(P1') h0, `thin` says that each extreme zero set at P1 keeps a common zero for ALL P near P1. (3) By `lc` the lattice at P is then the lattice at P1.

Notes on the statements. No cited theorem, no genericity hypothesis.

=== STATEMENTS
The facts of this file have no statement in words yet; the Lean statement decides.
-/

/-! # Facet every dimension: onewin

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology

namespace PT4.Dm.W

open PT4.Dm

open PT4.Dim (F5 FF Ix one)

section

variable {r nb : ℕ} {I V J : Type} [Fintype I] [Fintype V] [Fintype J] {θ : FF r ≃ₗ[ℝ] EV (r + 5)} {h0 : EV (r + 5)} {d : Pd r J} {q : J → V ⊕ I} {A : Dat r J nb} {W Δ B : ℕ} {inc : V → I → Prop}

theorem OC.og {y : V → EV (r + 5)} {P G : I → EV (r + 5)} (h : OC θ h0 d q W Δ y P G) : OG θ d q Δ (cA (θ (one, 0)) y P G) := ⟨fun c => (h.bd c).2.1, h.ht, h.pin⟩

theorem OC.gn {y : V → EV (r + 5)} {P G : I → EV (r + 5)} (h : OC θ h0 d q W Δ y P G) (e e' : I) (k : e' ≠ e) : 0 < P e ⬝ᵥ gA (θ (one, 0)) (P e') (G e') := by
  have a := h.s2 e e' k
  have b := mul_pos (h.up e') (h.inn e).o
  unfold ab at a
  show 0 < P e ⬝ᵥ geo θ (P e') (G e')
  linarith

theorem pf_ne {n : EV (r + 5)} (n0 : n ≠ 0) : pf θ n ≠ 0 := fun e => n0 (by
  ext i
  have := LinearMap.congr_fun e (θ.symm (Pi.single i 1))
  show n i = 0
  have h : pf θ n (θ.symm (Pi.single i 1)) = n ⬝ᵥ Pi.single i 1 := by show n ⬝ᵥ θ (θ.symm _) = _; rw [LinearEquiv.apply_symm_apply]
  rw [h, dotProduct_single, mul_one] at this
  exact this)

end

end PT4.Dm.W
