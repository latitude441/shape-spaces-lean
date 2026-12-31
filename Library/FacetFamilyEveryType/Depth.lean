/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetEveryType.Alg
public import Library.FacetFamilyEveryType.Frame
public import Library.FacetEveryType.Cut
public import Library.FacetEveryType.HostDef
public import Library.FacetEveryType.HostPol
public import Library.FacetEveryType.Glue
public import Library.FacetLists.Reg

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

Depths that are positive functions regular over Q.
(low) For positive regular g_1, .., g_n the function r = 1 / (1 + sum 1/g_i) is regular over Q, and 0 < r <= 1, r < g_i. (coordinates) For a corner v and a form t let d(t) be the coordinates of t in the basis s, H_(Hv v 0), .., H_(Hv v 3): the entries of t M^(-1), M the matrix with these rows. They are regular over Q. |d_i| < Kb(t) = 5 + sum d_i^2. In the basis s, H/e the coordinates are d_4, e d_m, so for e <= 1 they are < Kb(t) too. (corner) If z is > 0 at u_v and e <= z(u_v) / (120 Kb(z)), then z >= (z(u_v)/2) s on the small cell of v: there 0 <= H_m <= 40 e s, so sum |d_m| H_m <= 40 e Kb s. (edge) If 60 e <= z(u_v), z(f_b) for all v, b, then z >= 60 e s on the cone X.
So `Sm` holds for all e with 0 < e <= r, and `ParR` for all c with 0 < c <= r', with r, r' regular over Q.

Notes on the statements. The set S = Basic E0 H0 is any basic set, compact or not; r may go to 0 at its ends. No cited theorem.

=== STATEMENTS
* fam_low : For positive regular functions g_1, .., g_n the function 1 / (1 + sum 1/g_i) is regular, positive and below each g_i (`fam_low`). So there are depths e(y), c(y) that are positive regular functions of y and satisfy `ParR` for every y (`depth_e`, `depth_c`). No bound that is uniform in y is used.
-/

/-! # Facet family every type: depth

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology PT4.Ari

namespace PT4.Fa

open PT4.Fv PT4Fin PT4.Sm2 PT4.Fk PT4.Pa PT4.Fp

section reg

variable {σ : Type} {E0 H0 : Finset (MvPolynomial σ ℚ)}

theorem Reg.one : Reg E0 H0 fun _ => (1 : ℝ) := by simpa using Reg.const (E := E0) (H := H0) 1

theorem Reg.zero : Reg E0 H0 fun _ => (0 : ℝ) := by simpa using Reg.const (E := E0) (H := H0) 0

/-- the ring of the functions regular over Q -/
def RR (E0 H0 : Finset (MvPolynomial σ ℚ)) : Subring (Basic E0 H0 → ℝ) where
  carrier := {f | Reg E0 H0 f}
  mul_mem' h1 h2 := Reg.mul h1 h2
  one_mem' := Reg.one
  add_mem' h1 h2 := Reg.add h1 h2
  zero_mem' := Reg.zero
  neg_mem' h := Reg.neg h

theorem Reg.dot {n : Type} [Fintype n] {f g : Basic E0 H0 → n → ℝ} (hf : ∀ i, Reg E0 H0 fun y => f y i) (hg : ∀ i, Reg E0 H0 fun y => g y i) : Reg E0 H0 fun y => f y ⬝ᵥ g y :=
  Reg.sum _ fun i => (hf i).mul (hg i)

theorem Reg.inv {g : Basic E0 H0 → ℝ} (hg : Reg E0 H0 g) (h0 : ∀ y, g y ≠ 0) : Reg E0 H0 fun y => (g y)⁻¹ := by
  have := Reg.div Reg.one hg h0; simpa only [one_div] using this

variable {n : Type} [Fintype n] [DecidableEq n]

theorem Reg.iv {A : Basic E0 H0 → Matrix n n ℝ} (h : ∀ i j, Reg E0 H0 fun y => A y i j) (d : ∀ y, (A y).det ≠ 0) (i j : n) : Reg E0 H0 fun y => PT4.Pa.iv (A y) i j := by
  let A' : Matrix n n (RR E0 H0) := fun i j => ⟨fun y => A y i j, h i j⟩
  let ψ : Basic E0 H0 → RR E0 H0 →+* ℝ := fun y => (Pi.evalRingHom (fun _ => ℝ) y).comp (RR E0 H0).subtype
  have e : ∀ y, (ψ y).mapMatrix A' = A y := fun y => rfl
  have h1 : Reg E0 H0 fun y => (A y).det := by
    have : (fun y => (A y).det) = (A'.det : Basic E0 H0 → ℝ) := by
      funext y; rw [← e, ← RingHom.map_det]; rfl
    rw [this]; exact A'.det.2
  have h2 : Reg E0 H0 fun y => (A y).adjugate i j := by
    have : (fun y => (A y).adjugate i j) = (A'.adjugate i j : Basic E0 H0 → ℝ) := by
      funext y; rw [← e, ← RingHom.map_adjugate]; rfl
    rw [this]; exact (A'.adjugate i j).2
  exact (Reg.inv h1 d).mul h2

theorem fam_low {ι : Type} [Finite ι] (g : ι → Basic E0 H0 → ℝ) (hg : ∀ i, Reg E0 H0 (g i)) (g0 : ∀ i y, 0 < g i y) :
    ∃ r : Basic E0 H0 → ℝ, Reg E0 H0 r ∧ ∀ y, 0 < r y ∧ r y ≤ 1 ∧ ∀ i, r y < g i y := by
  classical
  have := Fintype.ofFinite ι
  have S0 : ∀ y, 0 ≤ ∑ i, (g i y)⁻¹ := fun y => Finset.sum_nonneg fun i _ => (inv_pos.2 (g0 i y)).le
  refine ⟨fun y => (1 + ∑ i, (g i y)⁻¹)⁻¹, Reg.inv (Reg.one.add (Reg.sum _ fun i => Reg.inv (hg i) fun y => (g0 i y).ne')) fun y => by have := S0 y; positivity, fun y => ⟨by have := S0 y; positivity, ?_, fun i => ?_⟩⟩
  · exact inv_le_one_of_one_le₀ (by have := S0 y; linarith)
  · refine inv_lt_of_inv_lt₀ (g0 i y) ?_
    have := Finset.single_le_sum (f := fun i => (g i y)⁻¹) (fun i _ => (inv_pos.2 (g0 i y)).le) (Finset.mem_univ i)
    linarith

end reg

end PT4.Fa
