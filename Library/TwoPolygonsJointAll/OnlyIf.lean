/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoPolygonsJointAll.ClassFlags
public import Library.TwoPolygonsJoint.OnlyIf
public import Library.TwoPolygonsJointAll.NullDefs
public import Library.TwoPolygonsJointAll.Definable

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

The half "only if" with an explicit, so semialgebraic, null-homotopy: `jointOnlyIfX`, `jointOnlyIfS`.

(1) ExplI is a class in the sense of `HCls`: under t -> 1 - t the function t goes to 1 + (-1) t, under t = 0 it goes to 0, and the rules +, x, inverse, square root commute with both substitutions. A function of y alone is in ExplI if and only if it is explicit (put t = 0). `null_frame` for the class ExplI gives the frame data and the homotopy.
(3) A function in ExplI is continuous and is the restriction of a function with a definable graph, by the rules DF (Tarski-Seidenberg is used only there). The graph over [0,1] x S is the part 0 <= t <= 1, y in S. (4) The homotopy of NullS goes from the constant to M, so t is replaced by 1 - t.

Notes on the statements. `jointOnlyIf_again`: JointOnlyIfS gives back JointOnlyIf. No cited theorem.

=== STATEMENTS
* ExplI : The functions of (t, y), t in [0,1], y in S, that are built from t and the explicit functions of y by +, x, inverse (no zero) and square root (of a positive function). `NullFrameX g h`: frame data that are explicit functions of y, and a homotopy in SO(3) from the frame map M to a constant with entries in ExplI.
-/

/-! # Two polygons joint all: only if

An extract: this file holds only a part of the declarations of a larger file. -/

open Matrix unitInterval Module Topology PT4.Ari

namespace PT4.Jk

open PT4.Jc PT4.Jl PT4.Dm PT4.Fp

open PT4Fin (Eh hom)

variable {s : Type} {E H : Finset (MvPolynomial s ℚ)}

/-! ## 1. The explicit functions of (t, y) -/
/-- explicit functions on [0,1] x S -/
inductive ExplI (E H : Finset (MvPolynomial s ℚ)) : (I × Basic E H → ℝ) → Prop
  | tm : ExplI E H fun z => (z.1 : ℝ)
  | bas {f} : Expl E H f → ExplI E H fun z => f z.2
  | add {f f'} : ExplI E H f → ExplI E H f' → ExplI E H fun z => f z + f' z
  | mul {f f'} : ExplI E H f → ExplI E H f' → ExplI E H fun z => f z * f' z
  | inv {f} : ExplI E H f → (∀ z, f z ≠ 0) → ExplI E H fun z => (f z)⁻¹
  | sqrt {f} : ExplI E H f → (∀ z, 0 < f z) → ExplI E H fun z => Real.sqrt (f z)

theorem ExplI.sy {g : I × Basic E H → ℝ} (h : ExplI E H g) : ExplI E H fun z => g (unitInterval.symm z.1, z.2) := by
  induction h with
  | tm =>
    have := ExplI.add (.bas (E := E) (H := H) (.con (isAlgebraic_one (R := ℚ) (A := ℝ)))) (.mul (.bas (.con (isAlgebraic_one (R := ℚ) (A := ℝ)).neg)) .tm)
    have e : (fun z : I × Basic E H => ((unitInterval.symm z.1 : I) : ℝ)) = fun z => (1 : ℝ) + -1 * (z.1 : ℝ) := funext fun z => by rw [unitInterval.coe_symm_eq]; ring
    show ExplI E H fun z => ((unitInterval.symm z.1 : I) : ℝ)
    rw [e]; exact this
  | bas h => exact .bas h
  | add _ _ a b => exact .add a b
  | mul _ _ a b => exact .mul a b
  | inv _ h0 a => exact .inv a fun _ => h0 _
  | sqrt _ h0 a => exact .sqrt a fun _ => h0 _

/-- at t = 0 -/
theorem ExplI.at0 {g : I × Basic E H → ℝ} (h : ExplI E H g) : Expl E H fun y => g (0, y) := by
  induction h with
  | tm => exact .con (a := ((0 : I) : ℝ)) (by simpa using (isAlgebraic_zero (R := ℚ) (A := ℝ)))
  | bas h => exact h
  | add _ _ a b => exact .add a b
  | mul _ _ a b => exact .mul a b
  | inv _ h0 a => exact .inv a fun _ => h0 _
  | sqrt _ h0 a => exact .sqrt a fun _ => h0 _

theorem explI_cls (E H : Finset (MvPolynomial s ℚ)) : HCls {g | ExplI E H g} where
  cls := ⟨fun _ ha => .bas (.con ha), fun _ hf _ hg => .add hf hg, fun _ hf _ hg => .mul hf hg, fun _ hf h0 => .inv hf h0, fun _ hf h0 => .sqrt hf h0⟩
  tm := .tm
  sy := fun _ h => ExplI.sy h
  a0 := fun _ h => .bas (ExplI.at0 h)

theorem bc_iff {f : Basic E H → ℝ} : f ∈ bc {g | ExplI E H g} ↔ Expl E H f := ⟨fun h => ExplI.at0 h, fun h => .bas h⟩

theorem ExplI.cont {g : I × Basic E H → ℝ} (h : ExplI E H g) : Continuous g := by
  induction h with
  | tm => exact continuous_subtype_val.comp continuous_fst
  | bas h => exact (expl_cont h).comp continuous_snd
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b
  | inv _ h0 a => exact a.inv₀ h0
  | sqrt _ _ a => exact a.sqrt

/-- the graph is definable -/
theorem ExplI.df {g : I × Basic E H → ℝ} (h : ExplI E H g) : ∃ g' : (s ⊕ Unit → ℝ) → ℝ, PT4.Jc.DF g' ∧ ∀ z : I × Basic E H, g' (Sum.elim z.2.1 fun _ => (z.1 : ℝ)) = g z := by
  induction h with
  | tm => exact ⟨fun w => w (.inr ()), DF.crd _, fun _ => rfl⟩
  | bas h => obtain ⟨f', a, b⟩ := expl_df h; exact ⟨_, a.sub' Sum.inl, fun z => b z.2⟩
  | add _ _ h h' => obtain ⟨a, a1, a2⟩ := h; obtain ⟨b, b1, b2⟩ := h'; exact ⟨_, a1.add b1, fun y => by simp only [a2, b2]⟩
  | mul _ _ h h' => obtain ⟨a, a1, a2⟩ := h; obtain ⟨b, b1, b2⟩ := h'; exact ⟨_, a1.mul b1, fun y => by simp only [a2, b2]⟩
  | inv _ _ h => obtain ⟨a, a1, a2⟩ := h; exact ⟨_, a1.inv, fun y => by simp only [a2]⟩
  | sqrt _ _ h => obtain ⟨a, a1, a2⟩ := h; exact ⟨_, a1.sqrt, fun y => by simp only [a2]⟩

theorem expl_sa {f : Basic E H → ℝ} (h : Expl E H f) : SAlg (Grf f) := by
  obtain ⟨f', a, b⟩ := expl_df h
  exact grf_to (basic_dn E H) a b

end PT4.Jk
