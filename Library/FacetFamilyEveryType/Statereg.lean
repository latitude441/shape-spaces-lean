/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetFamilyEveryType.Good
public import Library.FacetFamilyEveryType.Depth
public import Library.FacetEveryType.Glue
public import Library.Restriction.Defs
public import Library.Universal.Top

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

The state y of a realization is one quotient of polynomials over Q in the coordinates of the realization.
For a facet F and any four vertices v of F let a(F, v) = det(W v_1, .., W v_4, .). In EVERY realization a(F, v) o g = l h_F with a number l that can be 0: if the four vectors W v_i are independent, `form_key` gives l /= 0; if not, the form is 0 on all vertices, so it is 0 (`form_any`). For each facet and each realization there is a choice v with l /= 0 (`five`, `form_ex`). Let c be a choice of four vertices on each facet. With the numbers B of `state_cont` put Num_c = 2 B(0,m) B(1,2), Den_c = B(0,m) B(1,2) - B(0,1) B(2,m). Then y_m Den_c = Num_c for EVERY c and every realization, and for each realization there is a c with Den_c /= 0. So y_m = (sum over c of Den_c Num_c) / (sum over c of Den_c^2), and the denominator has no zero. The set of choices is the same for all states, because all states have one table of zeros.

Notes on the statements. One formula for all realizations. No cited theorem.

=== STATEMENTS
* many : Let P be a class of real functions on a set X that has the rational constants and is closed under +, * and 1/f for f without zeros. If the coordinates of the vertices of a realization W_z, z in X, are in P, then the coordinates of its state y(z) are in P (`state_P`). The proof gives ONE quotient for all realizations: a sum over all choices of four vertices on each facet, with a sum of squares as denominator.
-/

/-! # Facet family every type: statereg

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.Ari

namespace PT4.Fr

open PT4.Fv PT4.Pa PT4.Fk PT4.Fa PT4.Fp PT4.Topo

/-- one quotient for many partial formulas -/
theorem many {X J : Type} [Fintype J] {Pr : (X → ℝ) → Prop} (hP : Alg Pr) {q : X → ℝ} {num den : J → X → ℝ} (hn : ∀ c, Pr (num c)) (hd : ∀ c, Pr (den c)) (e : ∀ c z, num c z = q z * den c z)
    (ex : ∀ z, ∃ c, den c z ≠ 0) : Pr q := by
  have ne : ∀ z, ∑ c, den c z * den c z ≠ 0 := fun z => by
    obtain ⟨c, hc⟩ := ex z
    exact (Finset.sum_pos' (f := fun c => den c z * den c z) (fun c _ => mul_self_nonneg _) ⟨c, Finset.mem_univ _, mul_self_pos.2 hc⟩).ne'
  have : q = fun z => (∑ c, den c z * num c z) / ∑ c, den c z * den c z := funext fun z => by
    rw [eq_div_iff (ne z), Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [e]; ring
  rw [this]
  exact hP.div (hP.sum _ fun c _ => hP.mul (hd c) (hn c)) (hP.sum _ fun c _ => hP.mul (hd c) (hd c)) ne

end PT4.Fr
