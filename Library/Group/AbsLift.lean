/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

(1) `diag_fun`. Let x_i be vectors, R a linear map with R x_i = r_i x_i, phi a real function. Let p be a polynomial with p(r_i) = phi(r_i) for the finitely many values r_i (Lagrange). Then p(R) x_i = p(r_i) x_i = phi(r_i) x_i. So x_i -> phi(r_i) x_i is induced by a linear map.
(2) `diag_prod`. Products of such factors are induced by linear maps (composition).
(3) `lift`. Let the x_i span E, let the finite group H (order n) act on the index set, and let s_a be linear with s_a x_i = k_a(i) x_(ai), k_a(i) > 0. Put mu_i = prod_a k_a(i)^(-1/n) and y_i = mu_i x_i. For b in H the linear map R_a = s_b^-1 s_a^-1 s_(ab) has R_a x_i = r_a(i) x_i with r_a(i) = k_(ab)(i) / (k_a(bi) k_b(i)). By (1) and (2) there is a linear map W_b with W_b x_i = prod_a r_a(i)^(1/n) x_i. Since a -> ab is a bijection of H, prod_a r_a(i)^(1/n) = mu_i^-1 mu_(bi) k_b(i)^-1. So s_b W_b y_i = y_(bi). The maps g_b = s_b W_b satisfy g_a g_b = g_(ab) on the y_i, and the y_i span E: g is a homomorphism.
(4) `unitary`. Let a finite group H act on V, dim V = d, by linear maps tau_a, and let B be a linear bijection of V onto R^d. The map z -> (B tau_a z)_a of V into the sum of |H| copies of R^d is injective, and tau_b permutes the coordinates. An orthonormal basis of the image gives a linear bijection Psi of V onto R^d with |Psi z|^2 = sum_a |B tau_a z|^2, and this is invariant.

Notes on the statements. E is any real vector space (no dimension in `lift`), the family x is finite and spans E, its members need not be independent. The factors k_a(i) and mu_i are positive; the positive sign is used for the roots of order n. E_d is EuclideanSpace R (Fin d). No cited theorem, no named hypothesis.

=== STATEMENTS
The facts of this file have no statement in words yet; the Lean statement decides.
-/

/-! # Group: abs lift

An extract: this file holds only a part of the declarations of a larger file. -/

open Module

namespace PT4.Abs

/-! ## 3. A finite group of linear maps is a group of isometries -/
/-- the Euclidean space of dimension d -/
abbrev Ed (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

end PT4.Abs
