/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoPolygonsJoint.Defs
public import Library.SemialgProj.Main
public import Library.TwoPolygonsJointAll.SmallFunctions
public import Library.TwoPolygonsJointAll.Words

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
`Dn P`: the property P of points of R^k is semialgebraic with real algebraic coefficients (the coefficients are further coordinates). It is closed under and, or, not, for all, there is, finite for all, and substitution of definable functions (`Dn.comp`). `DF f`: the graph of f is definable; closed under composition, +, -, x, inverse, square root, absolute value, max, min, cases.

Closure rules for sets and functions definable over the real algebraic numbers.
Each rule is a Boolean operation, a change of names of coordinates, or a projection.

Notes on the statements. No cited theorem.

=== STATEMENTS
* basic_dn, ext0_v, expl_df : Closure rules for sets and functions definable over the real algebraic numbers.
* of : a definition by cases, or by a property that has one solution
* grf_to : The graph of a function on S
-/

/-! # Two polygons joint all: definable

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Filter Topology PT4.Sa

set_option linter.unusedSectionVars false

namespace PT4.Jc

open PT4.Jl (cf lif lif_val lift_sa)

variable {k j : Type}

def Dn (P : (k → ℝ) → Prop) : Prop := ∃ T : Set (k ⊕ Ralg → ℝ), SemiAlg T ∧ ∀ y, P y ↔ Sum.elim y cf ∈ T

theorem Dn.congr {P Q : (k → ℝ) → Prop} (h : Dn P) (e : ∀ y, Q y ↔ P y) : Dn Q := by
  obtain ⟨T, h1, h2⟩ := h; exact ⟨T, h1, fun y => (e y).trans (h2 y)⟩

theorem Dn.not {P : (k → ℝ) → Prop} (h : Dn P) : Dn fun y => ¬ P y := by
  obtain ⟨T, h1, h2⟩ := h; exact ⟨Tᶜ, h1.compl, fun y => not_congr (h2 y)⟩

theorem Dn.and {P Q : (k → ℝ) → Prop} (h : Dn P) (h' : Dn Q) : Dn fun y => P y ∧ Q y := by
  obtain ⟨T, h1, h2⟩ := h; obtain ⟨T', h1', h2'⟩ := h'; exact ⟨T ∩ T', h1.inter h1', fun y => and_congr (h2 y) (h2' y)⟩

theorem Dn.or {P Q : (k → ℝ) → Prop} (h : Dn P) (h' : Dn Q) : Dn fun y => P y ∨ Q y := by
  obtain ⟨T, h1, h2⟩ := h; obtain ⟨T', h1', h2'⟩ := h'; exact ⟨T ∪ T', h1.union h1', fun y => or_congr (h2 y) (h2' y)⟩

theorem Dn.imp {P Q : (k → ℝ) → Prop} (h : Dn P) (h' : Dn Q) : Dn fun y => P y → Q y := (h.not.or h').congr fun y => by tauto

theorem Dn.fin {ι : Type} [Finite ι] {P : ι → (k → ℝ) → Prop} (h : ∀ i, Dn (P i)) : Dn fun y => ∀ i, P i y := by
  choose T h1 h2 using h
  exact ⟨⋂ i, T i, SemiAlg.iInter h1, fun y => by rw [Set.mem_iInter]; exact forall_congr' fun i => h2 i y⟩

theorem Dn.triv (p : Prop) : Dn fun _ : k → ℝ => p := by
  by_cases h : p
  · exact ⟨Set.univ, sa_univ, fun y => by simp [h]⟩
  · exact ⟨∅, sa_empty, fun y => by simp [h]⟩

/-- other names of the coordinates -/
theorem Dn.sub {P : (k → ℝ) → Prop} (h : Dn P) (f : k → j) : Dn fun z : j → ℝ => P fun i => z (f i) := by
  obtain ⟨T, h1, h2⟩ := h
  refine ⟨_, h1.preimX (Sum.map f id), fun z => (h2 _).trans ?_⟩
  have : (Sum.elim (fun i => z (f i)) cf : k ⊕ Ralg → ℝ) = fun i => (Sum.elim z cf : j ⊕ Ralg → ℝ) (Sum.map f id i) := by funext i; rcases i with i | i <;> rfl
  rw [this]; rfl

theorem Dn.ex {κ : Type} [Finite κ] {P : (k ⊕ κ → ℝ) → Prop} (h : Dn P) : Dn fun y : k → ℝ => ∃ t : κ → ℝ, P (Sum.elim y t) := by
  obtain ⟨T, h1, h2⟩ := h
  let r : (k ⊕ κ) ⊕ Ralg → (k ⊕ Ralg) ⊕ κ := Sum.elim (Sum.elim (fun i => .inl (.inl i)) fun i => .inr i) fun a => .inl (.inr a)
  refine ⟨_, exists_sum κ (h1.preimX r), fun y => exists_congr fun t => (h2 _).trans ?_⟩
  have : (Sum.elim (Sum.elim y t) cf : (k ⊕ κ) ⊕ Ralg → ℝ) = fun i => (Sum.elim (Sum.elim y cf) t : (k ⊕ Ralg) ⊕ κ → ℝ) (r i) := by funext i; rcases i with (i | i) | i <;> rfl
  rw [this]; rfl

theorem Dn.all {κ : Type} [Finite κ] {P : (k ⊕ κ → ℝ) → Prop} (h : Dn P) : Dn fun y : k → ℝ => ∀ t : κ → ℝ, P (Sum.elim y t) := h.not.ex.not.congr fun y => by push Not; rfl

theorem Dn.zero (p : MvPolynomial k ℚ) : Dn fun y : k → ℝ => MvPolynomial.aeval y p = 0 := by
  refine ⟨_, sa_zero (MvPolynomial.rename Sum.inl p), fun y => ?_⟩
  show _ ↔ (MvPolynomial.aeval (Sum.elim y cf : k ⊕ Ralg → ℝ) (MvPolynomial.rename Sum.inl p) : ℝ) = 0
  rw [MvPolynomial.aeval_rename]; rfl

theorem Dn.pos (p : MvPolynomial k ℚ) : Dn fun y : k → ℝ => 0 < MvPolynomial.aeval y p := by
  refine ⟨_, sa_pos (MvPolynomial.rename Sum.inl p), fun y => ?_⟩
  show _ ↔ (0 : ℝ) < MvPolynomial.aeval (Sum.elim y cf : k ⊕ Ralg → ℝ) (MvPolynomial.rename Sum.inl p)
  rw [MvPolynomial.aeval_rename]; rfl

/-! ## Functions -/
/-- the graph is definable -/
def DF (f : (k → ℝ) → ℝ) : Prop := Dn fun z : k ⊕ Unit → ℝ => z (.inr ()) = f fun i => z (.inl i)

theorem DF.poly (p : MvPolynomial k ℚ) : DF fun y : k → ℝ => MvPolynomial.aeval y p := by
  refine (Dn.zero (MvPolynomial.X (.inr ()) - MvPolynomial.rename Sum.inl p : MvPolynomial (k ⊕ Unit) ℚ)).congr fun z => ?_
  rw [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_rename, sub_eq_zero]; rfl

theorem DF.crd (i : k) : DF fun y : k → ℝ => y i := by simpa using DF.poly (MvPolynomial.X i : MvPolynomial k ℚ)

theorem DF.con {a : ℝ} (ha : IsAlgebraic ℚ a) : DF fun _ : k → ℝ => a := by
  let a' : Ralg := ⟨a, mem_algebraicClosure_iff.2 ha⟩
  refine ⟨_, sa_zero (MvPolynomial.X (.inl (.inr ())) - MvPolynomial.X (.inr a') : MvPolynomial ((k ⊕ Unit) ⊕ Ralg) ℚ), fun z => ?_⟩
  show _ ↔ MvPolynomial.aeval _ _ = 0
  rw [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_X, sub_eq_zero]; rfl

theorem DF.rat (q : ℚ) : DF fun _ : k → ℝ => (q : ℝ) := DF.con (isAlgebraic_algebraMap (A := ℝ) q)

theorem DF.sub' {f : (k → ℝ) → ℝ} (h : DF f) (e : k → j) : DF fun z : j → ℝ => f fun i => z (e i) :=
  (Dn.sub h (Sum.map e id)).congr fun _ => Iff.rfl

/-- substitution of functions -/
theorem Dn.comp [Finite j] {P : (j → ℝ) → Prop} (h : Dn P) {f : j → (k → ℝ) → ℝ} (hf : ∀ i, DF (f i)) : Dn fun y => P fun i => f i y := by
  have a : Dn fun z : k ⊕ j → ℝ => (∀ i, z (.inr i) = f i fun a => z (.inl a)) ∧ P fun i => z (.inr i) :=
    (Dn.fin fun i => (Dn.sub (hf i) (Sum.elim Sum.inl fun _ => .inr i)).congr fun _ => Iff.rfl).and (h.sub Sum.inr)
  refine a.ex.congr fun y => ⟨fun q => ⟨fun i => f i y, fun _ => rfl, q⟩, ?_⟩
  rintro ⟨t, h1, h2⟩
  have : (fun i => f i y) = t := funext fun i => (h1 i).symm
  rw [this]; exact h2

theorem DF.comp [Finite j] {g : (j → ℝ) → ℝ} (h : DF g) {f : j → (k → ℝ) → ℝ} (hf : ∀ i, DF (f i)) : DF fun y => g fun i => f i y := by
  have := Dn.comp (k := k ⊕ Unit) h (f := Sum.elim (fun i z => f i fun a => z (.inl a)) fun _ z => z (.inr ())) (by
    rintro (i | i)
    · exact (hf i).sub' Sum.inl
    · exact DF.crd _)
  exact this.congr fun z => Iff.rfl

theorem Dn.lt {f g : (k → ℝ) → ℝ} (hf : DF f) (hg : DF g) : Dn fun y => f y < g y := by
  have := Dn.comp (Dn.pos (MvPolynomial.X true - MvPolynomial.X false : MvPolynomial Bool ℚ)) (f := fun b => if b then g else f) (by rintro (_ | _); exacts [hf, hg])
  exact this.congr fun y => by simp

theorem Dn.le {f g : (k → ℝ) → ℝ} (hf : DF f) (hg : DF g) : Dn fun y => f y ≤ g y := (Dn.lt hg hf).not.congr fun y => not_lt.symm

theorem Dn.eq {f g : (k → ℝ) → ℝ} (hf : DF f) (hg : DF g) : Dn fun y => f y = g y := ((Dn.le hf hg).and (Dn.le hg hf)).congr fun _ => le_antisymm_iff

theorem DF.add {f g : (k → ℝ) → ℝ} (hf : DF f) (hg : DF g) : DF fun y => f y + g y := by
  have h := DF.comp (DF.poly (MvPolynomial.X true + MvPolynomial.X false : MvPolynomial Bool ℚ)) (f := fun b => if b then f else g) (by rintro (_ | _); exacts [hg, hf])
  have e : (fun y => f y + g y) = fun y => MvPolynomial.aeval (fun b : Bool => (if b then f else g) y) (MvPolynomial.X true + MvPolynomial.X false : MvPolynomial Bool ℚ) := by
    funext y; rw [map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_X]; rfl
  rw [e]; exact h

theorem DF.mul {f g : (k → ℝ) → ℝ} (hf : DF f) (hg : DF g) : DF fun y => f y * g y := by
  have h := DF.comp (DF.poly (MvPolynomial.X true * MvPolynomial.X false : MvPolynomial Bool ℚ)) (f := fun b => if b then f else g) (by rintro (_ | _); exacts [hg, hf])
  have e : (fun y => f y * g y) = fun y => MvPolynomial.aeval (fun b : Bool => (if b then f else g) y) (MvPolynomial.X true * MvPolynomial.X false : MvPolynomial Bool ℚ) := by
    funext y; rw [map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]; rfl
  rw [e]; exact h

theorem DF.sub {f g : (k → ℝ) → ℝ} (hf : DF f) (hg : DF g) : DF fun y => f y - g y := by
  have h := DF.comp (DF.poly (MvPolynomial.X true - MvPolynomial.X false : MvPolynomial Bool ℚ)) (f := fun b => if b then f else g) (by rintro (_ | _); exacts [hg, hf])
  have e : (fun y => f y - g y) = fun y => MvPolynomial.aeval (fun b : Bool => (if b then f else g) y) (MvPolynomial.X true - MvPolynomial.X false : MvPolynomial Bool ℚ) := by
    funext y; rw [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_X]; rfl
  rw [e]; exact h

theorem DF.sum {ι : Type} (T : Finset ι) {f : ι → (k → ℝ) → ℝ} (h : ∀ i, DF (f i)) : DF fun y => ∑ i ∈ T, f i y := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using DF.rat (k := k) 0
  | insert i T hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

/-- a definition by cases, or by a property that has one solution -/
theorem DF.of {f : (k → ℝ) → ℝ} {P : (k ⊕ Unit → ℝ) → Prop} (h : Dn P) (e : ∀ y w, w = f y ↔ P (Sum.elim y fun _ => w)) : DF f :=
  h.congr fun z => by
    have : z = Sum.elim (fun i => z (.inl i)) fun _ => z (.inr ()) := by funext i; rcases i with i | i <;> rfl
    rw [e]; exact Iff.of_eq (congrArg P this.symm)

theorem DF.ite {P : (k → ℝ) → Prop} [DecidablePred P] (h : Dn P) {f g : (k → ℝ) → ℝ} (hf : DF f) (hg : DF g) : DF fun y => if P y then f y else g y :=
  DF.of (P := fun z => (P (fun i => z (.inl i)) ∧ z (.inr ()) = f fun i => z (.inl i)) ∨ (¬ P (fun i => z (.inl i)) ∧ z (.inr ()) = g fun i => z (.inl i))) (((h.sub Sum.inl).and hf).or ((h.sub Sum.inl).not.and hg)) fun y w => by
    by_cases q : P y <;> simp [q]

theorem DF.max {f g : (k → ℝ) → ℝ} (hf : DF f) (hg : DF g) : DF fun y => max (f y) (g y) := by
  classical
  have := DF.ite (Dn.le hf hg) hg hf
  simpa only [max_def] using this

theorem DF.min {f g : (k → ℝ) → ℝ} (hf : DF f) (hg : DF g) : DF fun y => min (f y) (g y) := by
  classical
  have := DF.ite (Dn.le hf hg) hf hg
  simpa only [min_def] using this

theorem DF.abs {f : (k → ℝ) → ℝ} (hf : DF f) : DF fun y => |f y| := by
  have := hf.max ((DF.rat 0).sub hf)
  have e : (fun y => |f y|) = fun y => Max.max (f y) (((0 : ℚ) : ℝ) - f y) := by funext y; rw [Rat.cast_zero, zero_sub]; rfl
  rw [e]; exact this

theorem DF.inv {f : (k → ℝ) → ℝ} (hf : DF f) : DF fun y => (f y)⁻¹ := by
  have h : DF fun v : Unit → ℝ => (v ())⁻¹ := DF.of (P := fun z => (z (.inl ()) = (0 : ℚ) ∧ z (.inr ()) = (0 : ℚ)) ∨ (z (.inl ()) * z (.inr ()) = (1 : ℚ)))
    (((Dn.eq (DF.crd _) (DF.rat 0)).and (Dn.eq (DF.crd _) (DF.rat 0))).or (Dn.eq ((DF.crd _).mul (DF.crd _)) (DF.rat 1))) fun y w => by
      by_cases q : y () = 0
      · simp [q]
      · simp only [Sum.elim_inl, Sum.elim_inr, q, Rat.cast_zero, Rat.cast_one, false_and, false_or]
        constructor
        · rintro rfl; exact mul_inv_cancel₀ q
        · intro h; exact eq_inv_of_mul_eq_one_right h
  exact h.comp (f := fun _ => f) fun _ => hf

theorem DF.sqrt {f : (k → ℝ) → ℝ} (hf : DF f) : DF fun y => Real.sqrt (f y) := by
  have h : DF fun v : Unit → ℝ => Real.sqrt (v ()) := DF.of (P := fun z => (z (.inl ()) ≤ (0 : ℚ) ∧ z (.inr ()) = (0 : ℚ)) ∨ ((0 : ℚ) ≤ z (.inl ()) ∧ (0 : ℚ) ≤ z (.inr ()) ∧ z (.inr ()) * z (.inr ()) = z (.inl ())))
    (((Dn.le (DF.crd _) (DF.rat 0)).and (Dn.eq (DF.crd _) (DF.rat 0))).or ((Dn.le (DF.rat 0) (DF.crd _)).and ((Dn.le (DF.rat 0) (DF.crd _)).and (Dn.eq ((DF.crd _).mul (DF.crd _)) (DF.crd _))))) fun y w => by
      simp only [Sum.elim_inl, Sum.elim_inr, Rat.cast_zero]
      constructor
      · rintro rfl
        rcases le_total (y ()) 0 with q | q
        · exact .inl ⟨q, Real.sqrt_eq_zero_of_nonpos q⟩
        · exact .inr ⟨q, Real.sqrt_nonneg _, Real.mul_self_sqrt q⟩
      · rintro (⟨q, h⟩ | ⟨q, h1, h2⟩)
        · rw [h, Real.sqrt_eq_zero_of_nonpos q]
        · rw [← h2, Real.sqrt_mul_self h1]
  exact h.comp (f := fun _ => f) fun _ => hf

/-! ## The link with `SAlg` -/
theorem dn_of {G : Set (k → ℝ)} (h : SAlg G) : Dn fun y => y ∈ G := lift_sa h

theorem dn_to {G : Set (k → ℝ)} (h : Dn fun y => y ∈ G) : SAlg G := by
  classical
  obtain ⟨T, ⟨F, hF, hB, rfl⟩, h2⟩ := h
  choose! E P hE using hB
  let σ : MvPolynomial (k ⊕ Ralg) ℚ → MvPolynomial k Ralg := fun p => MvPolynomial.aeval (Sum.elim MvPolynomial.X MvPolynomial.C) p
  have sv : ∀ p (y : k → ℝ), MvPolynomial.aeval y (σ p) = MvPolynomial.aeval (Sum.elim y cf : k ⊕ Ralg → ℝ) p := fun p y => by
    induction p using MvPolynomial.induction_on with
    | C a => simp [σ]
    | add p q hp hq => simp only [σ, map_add] at hp hq ⊢; rw [hp, hq]
    | mul_X p i hp =>
      simp only [σ, map_mul] at hp ⊢; rw [hp]; congr 1
      rcases i with i | i
      · simp
      · simp [cf]
  obtain ⟨n, ⟨e⟩⟩ : ∃ n, Nonempty (Fin n ≃ F) := by
    have := hF.fintype; exact ⟨_, ⟨(Fintype.equivFin F).symm⟩⟩
  refine ⟨n, fun i => (E (e i).1).image σ, fun i => (P (e i).1).image σ, ?_⟩
  ext y
  refine (h2 y).trans ?_
  have key : ∀ B ∈ F, (Sum.elim y cf ∈ B ↔ (∀ p ∈ (E B).image σ, MvPolynomial.aeval y p = (0 : ℝ)) ∧ ∀ p ∈ (P B).image σ, (0 : ℝ) < MvPolynomial.aeval y p) := fun B hB => by
    have h0 : Sum.elim y cf ∈ B ↔ Sum.elim y cf ∈ {v : k ⊕ Ralg → ℝ | (∀ f ∈ E B, MvPolynomial.aeval v f = 0) ∧ ∀ g ∈ P B, 0 < MvPolynomial.aeval v g} := by rw [← hE B hB]
    rw [h0]; simp only [Finset.forall_mem_image, sv]; rfl
  constructor
  · rintro ⟨B, hB, h⟩
    refine ⟨e.symm ⟨B, hB⟩, ?_⟩
    have := (key B hB).1 h
    dsimp only; rw [e.apply_symm_apply]; exact this
  · rintro ⟨i, h⟩
    exact ⟨_, (e i).2, (key _ (e i).2).2 h⟩

/-- the graph of a function on S -/
theorem grf_to {S : Set (k → ℝ)} (hS : Dn fun y => y ∈ S) {f : S → ℝ} {f' : (k → ℝ) → ℝ} (h : DF f') (e : ∀ y : S, f' y.1 = f y) : SAlg (Grf f) := by
  refine dn_to (((hS.sub Sum.inl).and h).congr fun z => ⟨?_, ?_⟩)
  · rintro ⟨y, rfl⟩; exact ⟨y.2, (e y).symm⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨_, h1⟩, ?_⟩
    funext i; rcases i with i | i
    · rfl
    · show z (.inr i) = _
      rw [← e]; exact h2

/-- a basic set over Q -/
theorem basic_dn {s : Type} (E H : Finset (MvPolynomial s ℚ)) : Dn fun y => y ∈ PT4.Ari.Basic E H := by
  have := (Dn.fin fun p : E => Dn.zero p.1).and (Dn.fin fun p : H => Dn.pos p.1)
  refine this.congr fun y => ⟨fun h => ⟨fun p => h.1 p.1 p.2, fun p => h.2 p.1 p.2⟩, fun h => ⟨fun p hp => h.1 ⟨p, hp⟩, fun p hp => h.2 ⟨p, hp⟩⟩⟩

open Classical in
/-- a function on S, with the value 0 outside S -/
noncomputable def ext0 {S : Set (k → ℝ)} (f : S → ℝ) : (k → ℝ) → ℝ := fun y => if h : y ∈ S then f ⟨y, h⟩ else 0

theorem ext0_v {S : Set (k → ℝ)} (f : S → ℝ) (y : S) : ext0 f y.1 = f y := by unfold ext0; rw [dite_eq_left y.2]

/-- explicit functions are definable -/
theorem expl_df {s : Type} {E H : Finset (MvPolynomial s ℚ)} {f : PT4.Ari.Basic E H → ℝ} (h : Expl E H f) : ∃ f' : (s → ℝ) → ℝ, DF f' ∧ ∀ y : PT4.Ari.Basic E H, f' y.1 = f y := by
  induction h with
  | reg h =>
    obtain ⟨p, q, h⟩ := h
    exact ⟨fun y => MvPolynomial.aeval y p * (MvPolynomial.aeval y q)⁻¹, (DF.poly p).mul (DF.poly q).inv, fun y => by rw [(h y).2]; exact (div_eq_mul_inv _ _).symm⟩
  | con h => exact ⟨_, DF.con h, fun _ => rfl⟩
  | add _ _ h h' => obtain ⟨a, a1, a2⟩ := h; obtain ⟨b, b1, b2⟩ := h'; exact ⟨_, a1.add b1, fun y => by simp only [a2, b2]⟩
  | mul _ _ h h' => obtain ⟨a, a1, a2⟩ := h; obtain ⟨b, b1, b2⟩ := h'; exact ⟨_, a1.mul b1, fun y => by simp only [a2, b2]⟩
  | inv _ _ h => obtain ⟨a, a1, a2⟩ := h; exact ⟨_, a1.inv, fun y => by simp only [a2]⟩
  | sqrt _ _ h => obtain ⟨a, a1, a2⟩ := h; exact ⟨_, a1.sqrt, fun y => by simp only [a2]⟩

end PT4.Jc
