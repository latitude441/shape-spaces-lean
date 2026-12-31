/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetKAllDim.Win
public import Library.FacetKAllDim.Fam
public import Library.Joint.Lattice
public import Library.Joint.Fam
public import Library.FacetAllDim.Win

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

For each k >= 1 a family of k bases with one window: the family of the hypothesis `WinFam`.

Let A_s (s = 0..K) be the rigid family with K+1 members and B the system with the window of size q and the ghost cap D: x^2 + z^2 = (2q+2)^2 round the centre (b,k). Let C_s = A_s join B. The caps of B are moved by (T1,T2), far from the caps of A_s; the columns of C_s are those of A_s, then those of B, and the last ones do not depend on s. The base B_s: sides, integer caps, caps of A_s and of B without D; OK = the cells valid for C_s, with D.
`good`: `cgood`. `ok`, `zs`: the tables of signs of the C_s, and of the C_s without D, are equal (`sameJ`). `lat`: the systems without D are grids with one table that agree from the column n0-2 on, so `lattice_loc` holds. `pos`: normal form of a form. `rig`: by `crig` the forms come from a planar solution a; on the columns of A_s it is the solution of a member s' of the rigid family; on the columns of B it is the identity, because (I4) holds for the caps of B without D. `ne`: `col_core`, two members differ in a column. The window: for x in Xi the column T1 + b + x is there; the cells in the window are not in OK because D is negative there; the caps of A_s are positive for x >= N1, the caps of B for z >= T2 + k - (q+1), the integer caps at all columns < N and rows < M. The columns up to n0 - 1 are <= N1 + 50 and the last one is N + 100, so both are more than q away from the centre.

Put d = r + 4. Let FF be the space of the functions a0 + a1 x + a2 X + a3 z + a4 Z, and FF_r = FF + R s_1 + .. + R s_r. A cell (t,c) of a base gives the form A(t,c): the value at (x_t, x_t^2, z_c, z_c^2). Step 1, the bases. Each planar solution of the table is one of them. Let B be a system with a window: a square with the centre (b,k0) and the size q, and a ghost cap D that is negative on the square. Let C_s be the join of A_s and B, with B moved far away. The base B_s has as vectors the sides of the two polygons and all caps without D. The cells OK are the cells that are valid for all caps, D included. Then:
(a) the facts of the Host Lemma other than rigidity hold for each B_s (`cgood`);
(b) OK and the zeros of the vectors at all cells are the same for all s;
(c) a system for B_s in a space of dimension 5 has the forms of B_s' for one s' (`rig`): the reduction theorem gives planar columns a_t. On the columns of A_s they are the columns of a member s'. On the columns of B they are the old ones, because the rigidity of B uses only the caps without D;
(d) two different B_s are not linear images of each other (`ne`);
(e) all columns with the numbers >= n0 - 2 are common, and each cap is common or positive there.

Notes on the statements. `WinB` lists for one member the same facts as `win_base`. `win_baseK` holds for every K, N0, q, and every finite set Xi of algebraic numbers. No cited theorem, no table.

=== STATEMENTS
* sysJ_sub : Words (the polar side). d = r + 4. F5 = R^5 = the affine functions e0 + e1 x + e2 X + e3 z + e4 Z; FF r = F5 x R^r, the last r numbers are the coefficients of s_1, .., s_r. A base (`Base`) is a system of two polygons (side functions v_i, i in Z/n, and u_i, i in Z/m), finitely many caps in F5, and a form B.A t c on F5 for each cell (t,c); some cells are in OK. L is a finite list of further elements of FF r. The list LL of B and L: the sides, the caps, s_j, 1 - s_j, and L. Words (systems of caps). An ellipse cap is a function a x^2 + b z^2 - .. of the type `Ell`. A system has finitely many algebraic columns X between the integer columns, a list C of caps, and integer caps that are the same for all systems. A GHOST CAP is a cap that decides which cells are in OK but is no vector of the base; the other caps are named by a map g into the names of C. `SysJ` is the weak system: it does not say that the caps fix the columns.
* cvec_ne : No two caps of a weak system are proportional, on the common names
-/

/-! # Facet k all dim: base

An extract: this file holds only a part of the declarations of a larger file. -/

open Module

namespace PT4.Dim.K

open PT4.Dim

open PT4.Red hiding val aff

open PT4.Face

open PT4.Face.J (SysJ Fam XJ CJ sh sh_F Big big_exists card_XJ col_left col_right col_le col_ge cols_le sameJ)

open PT4.Arith hiding Layout Inc rim HasRim Exist layout exist form_val out known vec_ne vec_pos cap_pos off TL TL_apply middle

open PT4.Cls (VV EE gv gvec okc okc_iff Same XS Fr EE_cap gv_vec good_XS card_XS col_core okc_same Inc1)

/-- the caps without the ghost caps are a weak system -/
theorem sysJ_sub {β0 I : Type} {N M : ℕ} {X : Finset ℝ} {B : β0 ⊕ I → Ell} (h : SysJ N M X B) : SysJ N M X (B ∘ Sum.inl) where
  hX := h.hX
  ell := fun i => h.ell _
  I1 := fun i => h.I1 _
  prop := fun i j k e => Sum.inl_injective (h.prop _ _ k e)
  I3 := fun i e he => h.I3 (.inl i) e fun x hx z hz h0 hv => he x hx z hz h0 fun j => hv _

/-- no two caps of a weak system are proportional, on the common names -/
theorem cvec_ne {ι : Type} {N M c : ℕ} {X : Finset ℝ} {C : ι → Ell} (hA : SysJ N M X C) (h : X.card = c) {k k' : ι ⊕ {d : Ix0 // d.Ok N M c}} {l : ℝ}
    (e : (EE N M c X C k').vec = l • (EE N M c X C k).vec) : k = k' := by
  subst h; rw [EE_cap, EE_cap] at e; exact PT4.Face.J.vec_ne hA e

end PT4.Dim.K
