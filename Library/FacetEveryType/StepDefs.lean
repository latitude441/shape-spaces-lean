/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetEveryType.Thin
public import Library.FacetEveryType.HostDef

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

This file proves nothing.
WORDS. tauv = the form of the point q0 = (0,1;0,18) of the window, tauv . v = v0 + v2 + 18 v4. A star in the window frame is (-tauv; P). `Verts P x inc`: x are the vertices of its facet, with the table inc. `nor x` = the four numbers g of the vector x / x4 = Wv4 g (g3 = 0, because tauv . x = 0). `hat G` = (G0, G1, G2, 0). `geo (P e) (G e)` = the vector with the numbers G e on the plane P e. `InWin P0`: the star (-tauv; P0) lies well in the window: its vertices and one further vector for each plane are good for some algebraic pins; all forms P e are > 0 on the sides, rows and caps (they are near tauv, up to a factor); hat (G e) is beyond the plane e only, and near to it (`sep`). `FrameEx`: EACH STAR HAS A LINEAR FRAME IN WHICH IT LIES WELL IN THE WINDOW.

`starVert` gives the vertices x f of Phi0. The form S = sum of p0 e is > 0 on Phi0 minus 0 (`pt`). Take a linear chart of ker h0 with S as the last coordinate; F f in R^3 = the other coordinates of x f / S(x f). For each e let G* e be the mean of the F f with inc f e, moved a little outward (beyond e only); if the step is small then `sep` holds and F + G* : V + I -> R^3 is a 3-polytope (`PU6.IsPolytope`: a functional near p0 e, less a little, separates G* e; a vertex F f stays outside of the hull of the others). `pinsFour` for F + G* gives m, l, K, gap, u, z, q. Let u0 be the vector of `up`. L is the linear bijection with L(x f) = positive multiple of Wv4 (l^2 F0, l F1, l F2, 0) and L(M u0) = (1,0,0,0,0); a = -M h0.u0 > 0. G e = (l^2 G*0, l G*1, l G*2). For M -> infinity: P e / P e 0 -> tauv, geo (P e) (G e) 3 -> 0, and P e . Wv4 (hat ..) does not depend on M. At the limit all conditions are strict: `Good4` is that of `pinsFour`; tauv > 0 on sides, rows, caps; u j /= 0. So a large M does it. `FrameRed`: THE WAY BACK.

Let (h0; p0 + c(p0) h0) be a star, L, a from `FrameEx`. Take L' and a' > 0 with rational entries near L, a, and for h near h0 put L_h y = L' y + ( - h.y / a' - tauv . L' y ) (1,0,0,0,0). Then h.y = - a' tauv . (L_h y); L_h is a bijection near h0 (determinant), continuous in h, algebraic for algebraic h, with its inverse. The star goes to push L_h0 (p0 + c h0), near push L (p0 + c h0), so `InWin` holds. push L_h0 (p + c(p) h0) = push L_h0 p - a' c(p) tauv, so with the linear homeomorphism p -> P = push L_h0 p and c'(P) = - a' c(p) the statement `WinDense` gives the dense set. If `WGood` holds at P + c'(P) tauv then a list (h_j; p_j) near (h0; p + c(p) h0) goes to the lists push L_(h_j) p_j near it, algebraic; `Served.gl` with L_(h_j) and the factors a', 1 brings `Served` back. `Star` goes with linear bijections and positive factors of h.

Notes on the statements. No cited theorem.

=== STATEMENTS
The facts of this file have no statement in words yet; the Lean statement decides.
-/

/-! # Facet every type: step defs

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology

namespace PT4.Pb

open PT4.Fv PT4.Pa

open PT4.Fk (dv vd)

noncomputable def push (L : E5 ≃ₗ[ℝ] E5) {I : Type} (p : I → E5) : I → E5 := fun e => dv ((vd (p e)).comp L.symm.toLinearMap)

noncomputable def nor (x : E5) : Fin 4 → ℝ := ![x 1 / x 4, x 2 / x 4 - 1, x 3 / x 4, 0]

def hat (G : Fin 3 → ℝ) : Fin 4 → ℝ := ![G 0, G 1, G 2, 0]

structure Verts {I V : Type} [Fintype V] (P : I → E5) (x : V → E5) (inc : V → I → Prop) : Prop where
  ne : ∀ f, x f ≠ 0
  tau : ∀ f, tauv ⬝ᵥ x f = 0
  tab : ∀ e f, 0 ≤ P e ⬝ᵥ x f ∧ (P e ⬝ᵥ x f = 0 ↔ inc f e)
  gen : ∀ y, tauv ⬝ᵥ y = 0 → (∀ e, 0 ≤ P e ⬝ᵥ y) → ∃ c : V → ℝ, (∀ f, 0 ≤ c f) ∧ y = ∑ f, c f • x f
  incI : ∀ f f', (∀ e, inc f e → inc f' e) → f = f'
  two : ∀ f, ∃ e e', e ≠ e' ∧ inc f e ∧ inc f e'
  ex : ∀ e, ∃ f, inc f e

end PT4.Pb
