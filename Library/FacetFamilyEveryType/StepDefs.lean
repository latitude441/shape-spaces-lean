/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetFamilyEveryType.Thin
public import Library.FacetEveryType.StepDefs
public import Library.FacetEveryType.HostDef
public import Library.FacetGeneric.Family
public import Library.FacetLists.Reg

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

This file proves nothing. `FrameRedF` and `WinDenseF` do not depend on each other;
WORDS. `WGoodF P`: (-tauv; P) is a star with one full box in which each regular family over each non-empty basic set, for each N, is served, h = -tauv constant. `WinDenseF`: SOURCE.

`li_const` gives P1 near P0 and a rational G such that the lattice of the window is constant near P1 + c(P1) tauv (`thin`, `lc`). A regular family y -> P y with values near this point has regular window vectors: the vertices of the star are quotients of minors, `nor` divides by the last coordinate (> 0), the caps and the columns of the rational window are quotients with denominators Al > 0 and 7 +- z > 0. So `family_host` gives hosts with the states S = Basic E H, for each N; the lock is `conf_lock`. FIELDS. (up) if y is over L, then the columns, caps and vertices are over L, so the host is over L up to factors. (down) if the w_u are over L, then a rational chart turns them into affine points over L and `down_c` gives the coordinates of the state. `FrameRedF`: SOURCE.

Let (h0; p0 + c(p0) h0) be a star, L, a from `FrameExR`. Take L' and a' > 0 with rational entries near L, a, and L_h y = L' y + ( - h.y / a' - tauv . L' y ) (1,0,0,0,0) for h near h0: it is linear in h with rational coefficients, a bijection near h0. A family y -> (h y; p y) near (h0; p + c(p) h0), regular over Basic E H, goes to the family y -> push L_(h y) (p y): its entries are entries of the inverse matrix (det /= 0 in the box) times p y, so it is regular, and it is near push L_h0 (p + c(p) h0). `WGoodF` serves it; L_(h y)^-1 brings the hosts back: the zeros, signs, N and the pyramids do not change. FIELDS: if y is over L then h y and L_(h y)^-1 are over L, so the vertex rays stay over L. The lock has the map Psi o L_(h y); its last clause speaks of w and y only.

Notes on the statements. No cited theorem.

=== STATEMENTS
* InWinR, InWinOpenR, FrameExR : Definitions of four statements in the frame of the rational window; nothing is proved here.
-/

/-! # Facet family every type: step defs

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology PT4.Ari

namespace PT4.Fm

open PT4.Fv PT4.Pa PT4.Fp

open PT4.Pb (tauv push nor hat Verts cfg thn IsW Wv4 Good4 geo)

/-- x is a rational number -/
def IsRat (x : ℝ) : Prop := ∃ r : ℚ, x = r

/-- the star (-tauv; P0) lies well in the rational window -/
def InWinR {I : Type} [Fintype I] (P0 : I → E5) : Prop :=
  Star (-tauv) P0 ∧ ∃ (V : Type) (_ : Fintype V) (x : V → E5) (inc : V → I → Prop) (m : ℕ) (K γ : ℝ) (u z : Fin m → ℝ) (q : Fin m → Option (V ⊕ I)) (G : I → Fin 3 → ℝ),
    Verts P0 x inc ∧ (∀ f, 0 < x f 4) ∧ Pn4 K γ u z q ∧ (IsRat K ∧ (∀ j, IsRat (u j)) ∧ ∀ j, IsRat (z j)) ∧
    (∀ e, 0 < P0 e 0) ∧ Good4 u z q (cfg (fun f => nor (x f)) P0 G) ∧
    (∀ e, P0 e ⬝ᵥ Wv4 (hat (G e)) < 0) ∧ (∀ e e', e' ≠ e → 0 < P0 e ⬝ᵥ Wv4 (hat (G e'))) ∧
    (∀ e e', e' ≠ e → (P0 e ⬝ᵥ Wv4 (hat (G e))) * (P0 e' ⬝ᵥ Wv4 (hat (G e'))) < (P0 e ⬝ᵥ Wv4 (hat (G e'))) * (P0 e' ⬝ᵥ Wv4 (hat (G e)))) ∧
    (∀ e v, ¬ IsW v → 0 < P0 e ⬝ᵥ x4 K u z q (cfg (fun f => nor (x f)) P0 G) v) ∧ ∀ e j, u j - P0 e 1 / P0 e 0 ≠ 0

def InWinOpenR : Prop := ∀ (I : Type) [Fintype I] (P0 : I → E5), InWinR P0 → ∀ᶠ P in 𝓝 P0, InWinR P

def FrameExR : Prop :=
  ∀ (I : Type) [Fintype I] (h0 : E5) (p0 : I → E5), Star h0 p0 → ∃ (L : E5 ≃ₗ[ℝ] E5) (a : ℝ), 0 < a ∧ (∀ y, h0 ⬝ᵥ y = -(a * (tauv ⬝ᵥ L y))) ∧ InWinR (push L p0)

end PT4.Fm
