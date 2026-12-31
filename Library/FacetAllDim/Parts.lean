/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetAllDim.Thm
public import Library.FacetAllDim.LayDef

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

The whole proof of Theorem A for d >= 4, wired from the statements of the parts.

A flower has the first caps LA and their pins (`first`). The pins are a finite list of points of type 1 or 2 with different columns or rows; q0 and the q_R are inner points; so `layers` gives the steep caps and the linking caps. `place` puts all of it into the window of a base host (D2, D12) and gives `EndData`. Then `theoremADim_of_data`.

7.

Notes on the statements. (1.3) without "each element is the only common zero"; the facets as zero sets without the rank clause.

=== STATEMENTS
* Parts, theoremADim_of_parts : `Parts` is a structure of three statements: `first` (for each flower the first caps with pins exist, those of type 2 with a rational z), `layers` (the theorem `layers`), `place` (first caps and layers give `EndData`).
-/

/-! # Facet all dim: parts

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.Dim

open Module

open PU6 (IsPolytope IsFace)

open PT4Fin (IsFacet)

open Flo (Pt ev Inner Pin tag AlgPt First)

section

variable {r : ℕ} {I : Type} {G : I → Fin (r + 4 - 1) → ℝ} {φ : (ℝ × (Fin (r + 4 - 1) → ℝ)) →ₗ[ℝ] (ℝ × (Fin (r + 4) → ℝ))}
  {h : Dual ℝ (ℝ × (Fin (r + 4) → ℝ))} {g : Set I → Dual ℝ (ℝ × (Fin (r + 4) → ℝ))}

/-- the first caps of a flower -/
abbrev FirstOf (r : ℕ) {I : Type} (G : I → Fin (r + 4 - 1) → ℝ) (φ : (ℝ × (Fin (r + 4 - 1) → ℝ)) →ₗ[ℝ] (ℝ × (Fin (r + 4) → ℝ)))
    (h : Dual ℝ (ℝ × (Fin (r + 4) → ℝ))) (g : Set I → Dual ℝ (ℝ × (Fin (r + 4) → ℝ))) : Type :=
  First r (fun i => φ (1, G i)) h fun R : {R // IsFacet G R} => g R.1

/-- the names of LA: the w_f and the w'_R -/
abbrev CapN {I : Type} {d : ℕ} (G : I → Fin d → ℝ) : Type := I ⊕ {R : Set I // IsFacet G R}

/-- LA -/
abbrev FirstOf.LA (F : FirstOf r G φ h g) : CapN G → FF r := Sum.elim (fun i => F.J (φ (1, G i))) F.w'

/-- the rows of the pins of type 2 are rational -/
def FirstOf.Rat (F : FirstOf r G φ h g) : Prop := ∀ c a, F.pins.ty c = false → ∃ q : ℚ, (F.pins.pin c a).1 2 = q

/-- the layers for the pins of the first caps -/
abbrev FirstOf.Lay (F : FirstOf r G φ h g) (Y : (CapN G × (Fin 4 ⊕ Fin r)) × Fin (r + 2) → FF r) (M : Fin r × Bool → ℤ) : Prop :=
  Lay.Layers F.LA (fun p : CapN G × (Fin 4 ⊕ Fin r) => F.pins.ty p.1) (fun p => F.pins.pin p.1 p.2) (fun c : Option {R // IsFacet G R} => c.elim F.q0 F.q) Y M

end

/-- THE PARTS: three statements -/
structure Parts : Prop where
  /-- D5, D6, D7 -/
  first : ∀ (r : ℕ) (I : Type) [Fintype I] (G : I → Fin (r + 4 - 1) → ℝ) (φ : (ℝ × (Fin (r + 4 - 1) → ℝ)) →ₗ[ℝ] (ℝ × (Fin (r + 4) → ℝ)))
    (h : Dual ℝ (ℝ × (Fin (r + 4) → ℝ))) (g : Set I → Dual ℝ (ℝ × (Fin (r + 4) → ℝ))), IsFlower r G φ h g → ∃ F : FirstOf r G φ h g, F.Rat
  /-- D8, D10, D11 -/
  layers : ∀ (r : ℕ) (ι Pn Γ : Type) [Finite ι] [Finite Pn] [Finite Γ] (LA : ι → FF r), (∀ i, 0 < (LA i).1 2 ∧ 0 < (LA i).1 4) →
    ∀ (ty : Pn → Bool) (y : Pn → Pt r), (∀ a, Pin (ty a) (y a)) → (∀ a, AlgPt (y a)) → (∀ a, ty a = false → ∃ q : ℚ, (y a).1 2 = q) →
      (∀ a b, a ≠ b → ty a = ty b → tag (ty a) (y a) ≠ tag (ty b) (y b)) → ∀ g : Γ → Pt r, (∀ c, Inner (g c)) →
        ∃ (Y : Pn × Fin (r + 2) → FF r) (M : Fin r × Bool → ℤ), Lay.Layers LA ty y g Y M
  /-- D2 and D12 -/
  place : ∀ (r : ℕ) (I : Type) [Fintype I] (G : I → Fin (r + 4 - 1) → ℝ) (φ : (ℝ × (Fin (r + 4 - 1) → ℝ)) →ₗ[ℝ] (ℝ × (Fin (r + 4) → ℝ)))
    (h : Dual ℝ (ℝ × (Fin (r + 4) → ℝ))) (g : Set I → Dual ℝ (ℝ × (Fin (r + 4) → ℝ))), IsFlower r G φ h g → ∀ F : FirstOf r G φ h g, F.Rat →
      ∀ Y M, F.Lay Y M → Nonempty (EndData r G φ h g)

/-- THE WIRED PROOF: the parts give Theorem A and its strong form for every d ≥ 4 -/
theorem theoremADim_of_parts (P : Parts) : TheoremADim ∧ ∀ d, 4 ≤ d → TheoremALock d := by
  refine theoremADim_of_data fun r I _ G φ h g W => ?_
  obtain ⟨F, hF⟩ := P.first r I G φ h g W
  obtain ⟨Y, M, hL⟩ := P.layers r (CapN G) (CapN G × (Fin 4 ⊕ Fin r)) (Option {R // IsFacet G R}) F.LA F.pos (fun p => F.pins.ty p.1) (fun p => F.pins.pin p.1 p.2)
    (fun p => F.pins.on _ _) (fun p => F.pins.alg _ _) (fun p hp => hF _ _ hp) (fun p q hpq _ he => hpq (F.pins.tags he)) (fun c => c.elim F.q0 F.q)
    (fun c => by cases c with
      | none => exact F.in0
      | some R => exact F.in1 R)
  exact P.place r I G φ h g W F hF Y M hL

/-! ## The hypotheses can be met -/
/-- the standard simplex -/
noncomputable def splx (d : ℕ) : Option (Fin d) → Fin d → ℝ := fun o => o.elim 0 fun i => Pi.single i 1

theorem splx_poly (d : ℕ) : IsPolytope (splx d) := by
  constructor
  · refine PT4Fin.affine_of_span _ (eq_top_iff.2 fun p _ => ?_)
    set W := Submodule.span ℝ (Set.range fun i => ((1, splx d i) : PT4Fin.Eh d))
    have h0 : ((1, 0) : PT4Fin.Eh d) ∈ W := Submodule.subset_span ⟨none, rfl⟩
    have h1 : ∀ k, ((0, Pi.single k 1) : PT4Fin.Eh d) ∈ W := fun k => by
      have : ((0, Pi.single k 1) : PT4Fin.Eh d) = (1, Pi.single k 1) - (1, 0) := by simp
      rw [this]
      exact W.sub_mem (Submodule.subset_span ⟨some k, rfl⟩) h0
    have e : p = p.1 • ((1, 0) : PT4Fin.Eh d) + ∑ k, p.2 k • ((0, Pi.single k 1) : PT4Fin.Eh d) := by
      refine Prod.ext ?_ (funext fun j => ?_)
      · simp [Prod.fst_sum]
      · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    rw [e]
    exact W.add_mem (W.smul_mem _ h0) (W.sum_mem fun k _ => W.smul_mem _ (h1 k))
  · refine PT4Fin.convexIndependent_of_faces _ fun o => ?_
    cases o with
    | none =>
      refine ⟨0, fun _ => 1, fun i => ?_, ?_⟩
      · cases i <;> simp [splx, Pi.single_apply]
      · ext i; cases i <;> simp [splx, Pi.single_apply]
    | some j =>
      refine ⟨1, fun k => if k = j then -1 else 0, fun i => ?_, ?_⟩
      · cases i with
        | none => simp [splx]
        | some i =>
          rcases eq_or_ne i j with rfl | hij
          · simp [splx]
          · simp [splx, hij, hij.symm]
      · ext i
        cases i with
        | none => simp [splx]
        | some i =>
          rcases eq_or_ne i j with rfl | hij
          · simp [splx]
          · simp [splx, hij, hij.symm]

end PT4.Dim
