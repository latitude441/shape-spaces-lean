/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetEveryType.HostDef
public import Library.FacetGeneric.Family

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

THE GLUEING THEOREM, part 1: hosts that stand in small cells of a cone, one at each corner, give a cone with both descriptions.
SETTING. K is any type of states. For each state j: forms A_p (p in P), cut forms h_v (v in G, the corners), vectors f_b (b in B). X+ = { all A_p >= 0 }. r v i are the names of the forms of the star at v. p0 is the only name that is in no star. `Geo` lists what is used:
(k1) each y in X+ with all h_v(y) >= 0 is a nonnegative combination of the f_b plus vectors z_v of the cones Phi_v = { h_v = 0, A_(r v i) >= 0 }; (far) on { h_v <= 0, A_(r v i) >= 0 } all other A_p and all other h_v' are > 0; the tables of the f_b; (frame) for neighbours v, v' a linear bijection that carries the common forms of the state j to positive multiples of those of the state j' is a positive scalar, and j = j'; (con) the graph of the corners is connected.
Vertices: the f_b and all vertices of all hosts; facets: the A_p and all hidden forms.
(hid) A hidden form s of the host at v is > 0 at each q with h_v(q) > 0 and all A_(r v i)(q) >= 0. For a vertex u of R_v let m_u = h_v(q) u - h_v(u) q; it is in Phi_v, so s(m_u) >= 0. For a zero u of s with h_v(u) < 0 this gives s(q) >= 0. Let s(q) = 0, and let M be the sum of the m_u over the zeros u of s. If a second form p is 0 at M, it is 0 at all zeros of s, so p is a multiple of s: no. So all p(M) > 0 = h_v(M) = s(M). For a vertex w on Phi, M - e w is in Phi_v for small e > 0, so s(w) <= 0. So s is 0 on Phi and is a multiple of h_v: no. (top) Let w be a vertex of R_v on Phi_v, and y a common zero of all A and s that are 0 at w. If h_v(y) > 0, then w - e y is in R_v for small e > 0, so it is a combination of vertices of R_v on the second facets through w; only w is one. So h_v(w - e y) = 0: no. The same for -y. So h_v(y) = 0 and y is a multiple of w. (complete) y with all forms >= 0: if all h_v(y) >= 0 use (k1) and the hosts, else y is in one R_v.

Notes on the statements. All hypotheses are the fields of `Geo` and `Hst`; `Hst` is `PT4.Pa.Served` at each corner. No cited theorem, no table.

=== STATEMENTS
The facts of this file have no statement in words yet; the Lean statement decides.
-/

/-! # Facet every type: glue

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix

namespace PT4.Pa

open PT4.Fv PT4Fin PT4.Sm2 PT4.Fk

section glue

variable {K : Type} {P G B I : Type} [Fintype P] [Fintype G] [Fintype B] [Fintype I]

variable {U S : G → Type} [∀ v, Fintype (U v)] [∀ v, Fintype (S v)]

variable {A : K → P → E5} {h : K → G → E5} {f : K → B → E5} {r : G → I → P} {p0 : P} {Zf : P → B → Prop} {adj : G → G → Prop}
  {x : ∀ v, K → U v → E5} {s : ∀ v, K → S v → E5} {Z : ∀ v, Option I ⊕ S v → U v → Prop}

/-- the table of zeros -/
def Tb (r : G → I → P) (Zf : P → B → Prop) (Z : ∀ v, Option I ⊕ S v → U v → Prop) : P ⊕ (Σ v, S v) → B ⊕ (Σ v, U v) → Prop
  | .inl p, .inl b => Zf p b
  | .inl p, .inr q => ∃ i, r q.1 i = p ∧ Z q.1 (.inl (some i)) q.2
  | .inr _, .inl _ => False
  | .inr t, .inr q => ∃ u : U t.1, q = ⟨t.1, u⟩ ∧ Z t.1 (.inr t.2) u

/-- the name of a facet of the host at v (the first one is not used) -/
def nmF (r : G → I → P) (p0 : P) (v : G) : Option I ⊕ S v → P ⊕ (Σ v, S v)
  | .inl none => .inl p0
  | .inl (some i) => .inl (r v i)
  | .inr σ => .inr ⟨v, σ⟩

end glue

end PT4.Pa
