/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoPolygonsJoint.Frames
public import Library.TwoPolygonsJointAll.SmallSteps
public import Library.TwoPolygonsJointAll.Words

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

The frame map in a class of functions, with the homotopy in a class; the semialgebraic null-homotopy.
As `frame_cls`: join the forms and the inner points by segments; the frame of a pair is found by finitely many sums, products, inverses and square roots, so it stays in each class of functions that is closed under them; the frame is determined by the forms and the centres, so the two ends are M0 and M. The class G is the continuous definable functions. Concatenation: H(2t) for t <= 1/2, Q(2t - 1) after it.

Notes on the statements. No cited theorem.

=== STATEMENTS
* cd_pull : The frame map in a class of functions, with the homotopy in a class; the semialgebraic null-homotopy.
* grf_df : a semialgebraic graph gives a definable function
* nullS_iff : `NullS` in the class of the continuous definable functions
-/

/-! # Two polygons joint all: frame choice

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology

set_option linter.unusedSectionVars false

namespace PT4.Jc

open PT4.Dm PT4.Fp PT4.Ari

/-- the continuous definable functions on S -/
def CD {k : Type} (S : Set (k → ℝ)) : Set (S → ℝ) := {f | Continuous f ∧ ∃ f' : (k → ℝ) → ℝ, DF f' ∧ ∀ y : S, f' y.1 = f y}

/-- the continuous definable functions on [0,1] x S -/
def CDT {k : Type} (S : Set (k → ℝ)) : Set (unitInterval × S → ℝ) := {f | Continuous f ∧ ∃ f' : (k ⊕ Unit → ℝ) → ℝ, DF f' ∧ ∀ x : unitInterval × S, f' (Sum.elim x.2.1 fun _ => x.1.1) = f x}

theorem cdt_cls {k : Type} (S : Set (k → ℝ)) : FunCls (CDT S) :=
  ⟨fun _ h => ⟨continuous_const, _, DF.con h, fun _ => rfl⟩,
   fun _ ⟨c, a, a1, a2⟩ _ ⟨d, b, b1, b2⟩ => ⟨c.add d, _, a1.add b1, fun x => by simp only [a2, b2]⟩,
   fun _ ⟨c, a, a1, a2⟩ _ ⟨d, b, b1, b2⟩ => ⟨c.mul d, _, a1.mul b1, fun x => by simp only [a2, b2]⟩,
   fun _ ⟨c, a, a1, a2⟩ h => ⟨c.inv₀ h, _, a1.inv, fun x => by simp only [a2]⟩,
   fun _ ⟨c, a, a1, a2⟩ _ => ⟨c.sqrt, _, a1.sqrt, fun x => by simp only [a2]⟩⟩

theorem cdt_snd {k : Type} {S : Set (k → ℝ)} {f : S → ℝ} (h : f ∈ CD S) : (fun x : unitInterval × S => f x.2) ∈ CDT S := by
  obtain ⟨c, a, a1, a2⟩ := h
  exact ⟨c.comp continuous_snd, _, a1.sub' Sum.inl, fun x => a2 x.2⟩

/-- a semialgebraic graph gives a definable function -/
theorem grf_df {k : Type} {S : Set (k → ℝ)} {f : S → ℝ} (h : SAlg (Grf f)) : ∃ f' : (k → ℝ) → ℝ, DF f' ∧ ∀ y : S, f' y.1 = f y := by
  refine ⟨ext0 f, ?_, ext0_v f⟩
  have d := dn_of h
  have w : DF fun x : k ⊕ Unit → ℝ => x (.inr ()) := DF.crd _
  refine DF.of (d.or ((d.ex.sub Sum.inl).not.and (Dn.eq w (DF.rat 0)))) fun y w => ?_
  simp only [Sum.elim_inl, Sum.elim_inr, Rat.cast_zero]
  have m : ∀ {w : Unit → ℝ}, (Sum.elim y w : k ⊕ Unit → ℝ) ∈ Grf f ↔ ∃ h : y ∈ S, w () = f ⟨y, h⟩ := fun {w} => by
    constructor
    · rintro ⟨y', e⟩
      have e1 : y = y'.1 := funext fun i => congrFun e (.inl i)
      subst e1; exact ⟨y'.2, congrFun e (.inr ())⟩
    · rintro ⟨h, e⟩; exact ⟨⟨y, h⟩, by funext i; rcases i with i | i; exacts [rfl, e]⟩
  by_cases q : y ∈ S
  · rw [ext0_v f ⟨y, q⟩]
    constructor
    · rintro rfl; exact .inl (m.2 ⟨q, rfl⟩)
    · rintro (r | ⟨r, -⟩)
      · obtain ⟨_, r⟩ := m.1 r; exact r
      · exact absurd ⟨fun _ => _, m.2 ⟨q, rfl⟩⟩ r
  · have e : ext0 f y = 0 := dite_eq_right q
    rw [e]
    constructor
    · rintro rfl; exact .inr ⟨fun ⟨t, r⟩ => by obtain ⟨r1, _⟩ := m.1 r; exact q r1, rfl⟩
    · rintro (r | ⟨-, r⟩)
      · obtain ⟨r1, _⟩ := m.1 r; exact absurd r1 q
      · exact r

theorem ent_c (i j : Fin 3) : Continuous fun A : SO3 => A.1 i j := (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)

/-- `NullS` in the class of the continuous definable functions -/
theorem nullS_iff {k : Type} {S : Set (k → ℝ)} (hS : Dn fun y => y ∈ S) {M : C(S, SO3)} : NullS M ↔ ∃ (c : SO3) (Q : unitInterval × S → SO3), EntM (CDT S) Q ∧ (∀ y, Q (0, y) = c) ∧ ∀ y, Q (1, y) = M y := by
  constructor
  · rintro ⟨c, H, h1, h2, h3, h4⟩
    refine ⟨c, fun x => H x.1.1 x.2, fun i j => ⟨?_, ?_⟩, h3, h4⟩
    · have : Continuous fun x : unitInterval × S => H x.1.1 x.2 := h1.comp_continuous (f := fun x : unitInterval × S => (x.1.1, x.2)) ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd) fun x => ⟨x.1.2, trivial⟩
      exact (ent_c i j).comp this
    · obtain ⟨f', a, b⟩ := grfT_df (h2 i j)
      exact ⟨f', a, fun x => b _ x.1.2 _⟩
  · rintro ⟨c, Q, h1, h2, h3⟩
    let pj : ℝ → unitInterval := Set.projIcc 0 1 zero_le_one
    have pv : ∀ t (ht : t ∈ Set.Icc (0 : ℝ) 1), pj t = ⟨t, ht⟩ := fun t ht => Set.projIcc_of_mem zero_le_one ht
    refine ⟨c, fun t y => Q (pj t, y), ?_, fun i j => ?_, fun y => ?_, fun y => ?_⟩
    · have cQ : Continuous Q := PT4.Jl.ent_cont fun i j => (h1 i j).1
      exact (cQ.comp ((continuous_projIcc.comp continuous_fst).prodMk continuous_snd)).continuousOn
    · obtain ⟨-, f', a, b⟩ := h1 i j
      exact grfT_to hS a fun t ht y => by simp only [pv t ht]; exact b (⟨t, ht⟩, y)
    · show Q (pj 0, y) = c
      rw [pv 0 ⟨le_rfl, zero_le_one⟩]; exact h2 y
    · show Q (pj 1, y) = _
      rw [pv 1 ⟨zero_le_one, le_rfl⟩]; exact h3 y

/-- concatenation -/
theorem nullS_cat {k : Type} [Finite k] {S : Set (k → ℝ)} (hS : Dn fun y => y ∈ S) {M0 M : C(S, SO3)} (h : NullS M0) {Q : unitInterval × S → SO3} (q1 : EntM (CDT S) Q) (q2 : ∀ y, Q (0, y) = M0 y) (q3 : ∀ y, Q (1, y) = M y) : NullS M := by
  classical
  obtain ⟨c, H, h1, h2, h3⟩ := (nullS_iff hS).1 h
  refine (nullS_iff hS).2 ⟨c, ?_⟩
  let r1 : unitInterval → unitInterval := fun t => ⟨min (2 * t.1) 1, le_min (by have := t.2.1; linarith) zero_le_one, min_le_right _ _⟩
  let r2 : unitInterval → unitInterval := fun t => ⟨max (2 * t.1 - 1) 0, le_max_right _ _, max_le (by have := t.2.2; linarith) zero_le_one⟩
  have c1 : Continuous r1 := by fun_prop
  have c2 : Continuous r2 := by fun_prop
  let K : unitInterval × S → SO3 := fun x => if x.1.1 ≤ 1 / 2 then H (r1 x.1, x.2) else Q (r2 x.1, x.2)
  have cH : Continuous H := PT4.Jl.ent_cont fun i j => (h1 i j).1
  have cQ : Continuous Q := PT4.Jl.ent_cont fun i j => (q1 i j).1
  have cK : Continuous K := by
    refine Continuous.if_le (cH.comp ((c1.comp continuous_fst).prodMk continuous_snd)) (cQ.comp ((c2.comp continuous_fst).prodMk continuous_snd)) (continuous_subtype_val.comp continuous_fst) continuous_const fun x hx => ?_
    have e1 : r1 x.1 = 1 := Subtype.ext (by show min (2 * x.1.1) 1 = 1; rw [hx]; norm_num)
    have e2 : r2 x.1 = 0 := Subtype.ext (by show max (2 * x.1.1 - 1) 0 = 0; rw [hx]; norm_num)
    show H (r1 x.1, x.2) = Q (r2 x.1, x.2)
    rw [e1, e2, h3, q2]
  have cmp : ∀ {f : (k ⊕ Unit → ℝ) → ℝ} {ρ : (k ⊕ Unit → ℝ) → ℝ}, DF f → DF ρ → DF fun z => f (Sum.elim (fun i => z (.inl i)) fun _ => ρ z) := fun {f ρ} hf hρ => by
    have := hf.comp (f := Sum.elim (fun i (z : k ⊕ Unit → ℝ) => z (.inl i)) fun _ => ρ) (by rintro (i | i); exacts [DF.crd _, hρ])
    have e : (fun z : k ⊕ Unit → ℝ => f (Sum.elim (fun i => z (.inl i)) fun _ => ρ z)) = fun z => f fun i => (Sum.elim (fun i (z : k ⊕ Unit → ℝ) => z (.inl i)) fun _ => ρ : k ⊕ Unit → (k ⊕ Unit → ℝ) → ℝ) i z := by
      funext z; congr 1; funext i; rcases i with i | i <;> rfl
    rw [e]; exact this
  refine ⟨K, fun i j => ⟨(ent_c i j).comp cK, ?_⟩, fun y => ?_, fun y => ?_⟩
  · obtain ⟨-, f, f1, f2⟩ := h1 i j
    obtain ⟨-, f', f1', f2'⟩ := q1 i j
    have t : DF fun z : k ⊕ Unit → ℝ => z (.inr ()) := DF.crd _
    have m1 := cmp f1 (((DF.rat 2).mul t).min (DF.rat 1))
    have m2 := cmp f1' ((((DF.rat 2).mul t).sub (DF.rat 1)).max (DF.rat 0))
    refine ⟨_, DF.ite (Dn.le t (DF.rat (1 / 2))) m1 m2, fun x => ?_⟩
    have half : ((1 / 2 : ℚ) : ℝ) = 1 / 2 := by norm_num
    simp only [Sum.elim_inl, Sum.elim_inr, half, K, Rat.cast_ofNat, Rat.cast_one, Rat.cast_zero]
    split_ifs
    · exact f2 (r1 x.1, x.2)
    · exact f2' (r2 x.1, x.2)
  · show (if (0 : ℝ) ≤ 1 / 2 then H (r1 0, y) else _) = c
    rw [ite_eq_left (by norm_num), show r1 0 = 0 from Subtype.ext (by simp [r1])]; exact h2 y
  · show (if (1 : ℝ) ≤ 1 / 2 then _ else Q (r2 1, y)) = M y
    rw [ite_eq_right (by norm_num), show r2 1 = 1 from Subtype.ext (by show max (2 * (1 : ℝ) - 1) 0 = 1; norm_num)]; exact q3 y

variable {s s' : Type} {E H : Finset (MvPolynomial s ℚ)} {E' H' : Finset (MvPolynomial s' ℚ)}

theorem expl_cd {f : Basic E H → ℝ} (h : Expl E H f) : f ∈ CD (Basic E H) := ⟨PT4.Jl.expl_cont h, expl_df h⟩

/-- composition with a regular map -/
theorem cd_pull [Finite s] {θ : Basic E' H' → Basic E H} (cθ : Continuous θ) (hθ : ∀ i, Reg E' H' fun y => (θ y).1 i) {f : Basic E H → ℝ} (h : f ∈ CD (Basic E H)) : (fun y => f (θ y)) ∈ CD (Basic E' H') := by
  obtain ⟨c, a, a1, a2⟩ := h
  choose t t1 t2 using fun i => expl_df (.reg (hθ i))
  refine ⟨c.comp cθ, _, a1.comp t1, fun y => ?_⟩
  exact (congrArg a (funext fun i => t2 i y)).trans (a2 _)

end PT4.Jc
