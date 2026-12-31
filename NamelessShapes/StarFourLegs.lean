/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.SignQuotients
public import NamelessShapes.FigureOne

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# A group of order three on the star with four legs

HAND PROOF. The set {x y = 0, x^2 + y^2 < 1} is a basic set, and it is the union of the four legs t u_k, 0 ≤ t < 1, with u_0 = (1,0), u_1 = (0,1), u_2 = (-1,0), u_3 = (0,-1). So it is homeomorphic to the star with four legs.
The map that takes the point t of the legs 0, 1, 2 to the point t of the legs 1, 2, 0 and fixes the leg 3 is continuous, because it is given by formulas with max(x,0) and the like. Its third power is the identity, so it gives an action of the group of order three.
The graph of each element is the union of the point 0 and of four segments {(t u_k, t u_l), 0 < t < 1}, and each of them is a basic set. So the graphs are semialgebraic over ℚ.
A point t u_k with t ≠ 0 is fixed if and only if k = 3. So the set of the fixed points is the leg 3, which is homeomorphic to [0,1). By Theorem C for the group with one element each non-empty basic set is a shape space with names, and [0,1) is not one (Example 7.1). So the set of the fixed points is not homeomorphic to a basic set.

STATEMENTS.
* `star_four_legs` : everything in the hand proof: the action on the basic set, its description on the legs, continuity, semialgebraic graphs, the set of the fixed points.

FIDELITY. The group of order three is ℤ/3, written with multiplication. The legs are numbered 0, 1, 2, 3. The hypotheses of Question 9.14 hold for this action except the one on the fixed points; `fixed_points_basic` in `SignQuotients.lean` says that this one is necessary. No published theorem is a hypothesis.
Reader verdict (an AI reader who compared the Lean statement with the printed sentences and did not see the proof; `CORRESPONDENCE.md` has the entry, `Readings/README.md` the list): `star_four_legs` FAITHFUL; the entry that it belongs to is FAITHFUL ON A SMALLER SCOPE because of `basic_maps_fixed_points` in `SignQuotients.lean`.
-/

open Set Topology MvPolynomial

namespace NamelessShapes.PrintedSentences

open NamelessShapes.Challenge NamelessShapes.Solution

/-- The basic set {x y = 0, x^2 + y^2 < 1} of the plane. -/
def cross : Set (Fin 2 → ℝ) := {p | p 0 * p 1 = 0 ∧ p 0 ^ 2 + p 1 ^ 2 < 1}

/-- The directions of the four legs of the cross. -/
def dir : Fin 4 → Fin 2 → ℚ := ![![1, 0], ![0, 1], ![-1, 0], ![0, -1]]

/-- The point t of the leg k of the cross. -/
def crossLeg (k : Fin 4) (t : Ico (0 : ℝ) 1) : cross :=
  ⟨fun i => t * (dir k i : ℝ), by
    obtain ⟨t, h0, h1⟩ := t
    fin_cases k <;> simp [dir, cross, abs_of_nonneg h0, h1]⟩

/-- The three legs 0, 1, 2 are permuted, and the leg 3 is fixed. -/
def turn : Fin 4 → Fin 4 := ![1, 2, 0, 3]

/-- The element a of ℤ/3 on the numbers of the legs. -/
def turns (a : ZMod 3) (k : Fin 4) : Fin 4 := if a = 0 then k else if a = 1 then turn k else turn (turn k)

theorem cross_surj (y : cross) : ∃ k t, crossLeg k t = y := by
  obtain ⟨p, h0, h1⟩ := y
  rcases mul_eq_zero.1 h0 with h | h
  · rw [h] at h1
    have a := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 (show p 1 ^ 2 < 1 by nlinarith))
    rcases le_total 0 (p 1) with s | s
    · exact ⟨1, ⟨p 1, s, a.2⟩, Subtype.ext (funext fun i => by fin_cases i <;> simp [crossLeg, dir, h])⟩
    · exact ⟨3, ⟨-p 1, by linarith, by linarith [a.1]⟩, Subtype.ext (funext fun i => by fin_cases i <;> simp [crossLeg, dir, h])⟩
  · rw [h] at h1
    have a := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 (show p 0 ^ 2 < 1 by nlinarith))
    rcases le_total 0 (p 0) with s | s
    · exact ⟨0, ⟨p 0, s, a.2⟩, Subtype.ext (funext fun i => by fin_cases i <;> simp [crossLeg, dir, h])⟩
    · exact ⟨2, ⟨-p 0, by linarith, by linarith [a.1]⟩, Subtype.ext (funext fun i => by fin_cases i <;> simp [crossLeg, dir, h])⟩

theorem cross_inj (k l : Fin 4) (s t : Ico (0 : ℝ) 1) (h : crossLeg k s = crossLeg l t) : (k = l ∧ s = t) ∨ ((s : ℝ) = 0 ∧ (t : ℝ) = 0) := by
  have h0 := congrFun (congrArg Subtype.val h) 0
  have h1 := congrFun (congrArg Subtype.val h) 1
  obtain ⟨s, s0, s1⟩ := s
  obtain ⟨t, t0, t1⟩ := t
  have h0 : s * (dir k 0 : ℝ) = t * (dir l 0 : ℝ) := h0
  have h1 : s * (dir k 1 : ℝ) = t * (dir l 1 : ℝ) := h1
  by_cases e : k = l
  · refine Or.inl ⟨e, Subtype.ext ?_⟩
    show s = t
    subst e
    fin_cases k <;> simp [dir] at h0 h1 <;> linarith
  · right
    show s = 0 ∧ t = 0
    fin_cases k <;> fin_cases l <;> first
      | exact absurd rfl e
      | (simp [dir] at h0 h1; constructor <;> linarith)

theorem crossLeg_continuous (k : Fin 4) : Continuous (crossLeg k) := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  fun_prop

/-- The parameter of a point on the leg k. -/
noncomputable def crossRead (k : Fin 4) (y : cross) : Ico (0 : ℝ) 1 :=
  ⟨max (y.1 0 * dir k 0 + y.1 1 * dir k 1) 0, le_max_right _ _, by
    obtain ⟨p, h0, h1⟩ := y
    have a := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 (show p 0 ^ 2 < 1 by nlinarith [sq_nonneg (p 1)]))
    have b := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 (show p 1 ^ 2 < 1 by nlinarith [sq_nonneg (p 0)]))
    refine max_lt ?_ one_pos
    fin_cases k <;> simp [dir] <;> linarith [a.1, a.2, b.1, b.2]⟩

theorem crossRead_continuous (k : Fin 4) : Continuous (crossRead k) := by
  have h : ∀ i, Continuous fun x : cross => x.1 i := fun i => (continuous_apply i).comp continuous_subtype_val
  refine Continuous.subtype_mk ?_ _
  exact (((h 0).mul continuous_const).add ((h 1).mul continuous_const)).max continuous_const

theorem crossRead_leg (k : Fin 4) (t : Ico (0 : ℝ) 1) : crossRead k (crossLeg k t) = t := by
  refine Subtype.ext ?_
  have := t.2.1
  fin_cases k <;> simp [crossRead, crossLeg, dir, this]

/-- A map f of the numbers of the legs gives a continuous map of the cross to itself, for each homeomorphism of the star with the cross. -/
theorem leg_map (f : Fin 4 → Fin 4) (H : Star 4 ≃ₜ cross) : Continuous fun y => H (Figure.legs f (H.symm y)) := by
  refine H.continuous.comp (Continuous.comp ?_ H.symm.continuous)
  exact continuous_quot_lift _ (continuous_quot_mk.comp (((continuous_of_discreteTopology (f := f)).comp continuous_fst).prodMk continuous_snd))

/-- An open segment from 0 to (u_k, u_l) in ℝ^4 is a basic set. -/
theorem segment_basic (k l : Fin 4) : IsBasic {p : Fin 2 ⊕ Fin 2 → ℝ | ∃ t : Ico (0 : ℝ) 1, 0 < (t : ℝ) ∧ p = Sum.elim (crossLeg k t).1 (crossLeg l t).1} := by
  classical
  let T : MvPolynomial (Fin 2 ⊕ Fin 2) ℚ := C (dir k 0) * X (.inl 0) + C (dir k 1) * X (.inl 1)
  refine ⟨(Finset.univ.image fun i => X (.inl i) - C (dir k i) * T) ∪ Finset.univ.image fun i => X (.inr i) - C (dir l i) * T, {T, 1 - T}, ?_⟩
  have eT : ∀ p : Fin 2 ⊕ Fin 2 → ℝ, aeval p T = (dir k 0 : ℝ) * p (.inl 0) + (dir k 1 : ℝ) * p (.inl 1) := fun p => by simp [T]
  have unit : (dir k 0 : ℝ) * dir k 0 + (dir k 1 : ℝ) * dir k 1 = 1 := by fin_cases k <;> simp [dir]
  ext p
  simp only [mem_ofPred_eq, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨t, t0, rfl⟩
    have e : aeval (Sum.elim (crossLeg k t).1 (crossLeg l t).1 : Fin 2 ⊕ Fin 2 → ℝ) T = t := by
      rw [eT]; show (dir k 0 : ℝ) * (t * dir k 0) + (dir k 1 : ℝ) * (t * dir k 1) = t
      linear_combination (t : ℝ) * unit
    refine ⟨?_, ?_⟩
    · rintro f (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · rw [map_sub, map_mul, e, aeval_X, aeval_C]; show (t : ℝ) * dir k i - (algebraMap ℚ ℝ) (dir k i) * t = 0
        rw [eq_ratCast]; ring
      · rw [map_sub, map_mul, e, aeval_X, aeval_C]; show (t : ℝ) * dir l i - (algebraMap ℚ ℝ) (dir l i) * t = 0
        rw [eq_ratCast]; ring
    · rintro f (rfl | rfl)
      · rw [e]; exact t0
      · rw [map_sub, map_one, e]; exact sub_pos.2 t.2.2
  · rintro ⟨h1, h2⟩
    have a := h2 T (Or.inl rfl)
    have b := h2 (1 - T) (Or.inr rfl)
    rw [map_sub, map_one, sub_pos] at b
    refine ⟨⟨aeval p T, a.le, b⟩, a, funext fun i => ?_⟩
    rcases i with i | i
    · have := h1 _ (Or.inl ⟨i, rfl⟩)
      rw [map_sub, map_mul, aeval_X, aeval_C, eq_ratCast, sub_eq_zero] at this
      rw [this]; exact mul_comm _ _
    · have := h1 _ (Or.inr ⟨i, rfl⟩)
      rw [map_sub, map_mul, aeval_X, aeval_C, eq_ratCast, sub_eq_zero] at this
      rw [this]; exact mul_comm _ _

/-- **After Question 9.14.** The cross {x y = 0, x^2 + y^2 < 1} is a basic set and is homeomorphic to the star with four legs. The group of order three acts on it by homeomorphisms with graphs that are semialgebraic over ℚ: it permutes three of the legs and fixes the points of the fourth.
The set of the points that the group fixes is homeomorphic to [0,1), the star with one leg, and it is not homeomorphic to any basic set.
HAND PROOF. See the head of the file. -/
theorem star_four_legs : IsBasic cross ∧
    ∃ (a : MulAction (Multiplicative (ZMod 3)) cross) (H : Star 4 ≃ₜ cross),
      (∀ (g : Multiplicative (ZMod 3)) (k : Fin 4) (t : Ico (0 : ℝ) 1), g • H (Quot.mk _ (k, t)) = H (Quot.mk _ (turns g.toAdd k, t))) ∧
      (∀ g : Multiplicative (ZMod 3), Continuous fun y : cross => g • y) ∧
      (∀ g : Multiplicative (ZMod 3), IsSemialgebraic {p : Fin 2 ⊕ Fin 2 → ℝ | ∃ y : cross, p = Sum.elim y.1 (g • y).1}) ∧
      Nonempty ({y : cross | ∀ g : Multiplicative (ZMod 3), g • y = y} ≃ₜ Ico (0 : ℝ) 1) ∧
      ∀ (ν : Type) [Finite ν] (B : Set (ν → ℝ)), IsBasic B → IsEmpty ({y : cross | ∀ g : Multiplicative (ZMod 3), g • y = y} ≃ₜ B) := by
  classical
  have hbas : IsBasic cross := ⟨{X 0 * X 1}, {1 - X 0 ^ 2 - X 1 ^ 2}, by
    ext p
    simp only [cross, mem_ofPred_eq, Finset.mem_singleton, forall_eq, map_mul, map_sub, map_one, map_pow, aeval_X]
    exact and_congr_right fun _ => ⟨fun h => by linarith, fun h => by linarith⟩⟩
  obtain ⟨H, hH⟩ := Figure.star_homeo crossLeg crossRead crossLeg_continuous crossRead_continuous crossRead_leg
    (fun k l => Subtype.ext (funext fun i => by simp [crossLeg, Figure.o])) cross_inj cross_surj
  let act : ZMod 3 → cross → cross := fun a y => H (Figure.legs (turns a) (H.symm y))
  have hact : ∀ a k t, act a (crossLeg k t) = crossLeg (turns a k) t := fun a k t => by
    show H (Figure.legs (turns a) (H.symm (crossLeg k t))) = _
    rw [← hH, H.symm_apply_apply, ← hH]; rfl
  have t0 : ∀ k, turns 0 k = k := by decide
  have tm : ∀ (a b : ZMod 3) k, turns (a + b) k = turns a (turns b k) := by decide
  let M : MulAction (Multiplicative (ZMod 3)) cross :=
    { smul := fun g y => act g.toAdd y
      one_smul := fun y => by
        obtain ⟨k, t, rfl⟩ := cross_surj y
        show act 0 _ = _
        rw [hact, t0]
      mul_smul := fun g h y => by
        obtain ⟨k, t, rfl⟩ := cross_surj y
        show act (g.toAdd + h.toAdd) _ = act g.toAdd (act h.toAdd _)
        rw [hact, hact, hact, tm] }
  have sm : ∀ (g : Multiplicative (ZMod 3)) k t, g • crossLeg k t = crossLeg (turns g.toAdd k) t := fun g k t => hact _ k t
  have fix3 : ∀ a : ZMod 3, turns a 3 = 3 := by decide
  have fixk : ∀ k, turns 1 k = k → k = 3 := by decide
  have fx : ∀ y : cross, (∀ g : Multiplicative (ZMod 3), g • y = y) ↔ ∃ t, crossLeg 3 t = y := fun y => by
    constructor
    · intro h
      obtain ⟨k, t, rfl⟩ := cross_surj y
      have h1 := h (Multiplicative.ofAdd 1)
      rw [sm] at h1
      rcases cross_inj _ _ _ _ h1 with ⟨h2, -⟩ | ⟨h2, -⟩
      · exact ⟨t, by rw [fixk k h2]⟩
      · exact ⟨t, Subtype.ext (funext fun i => by show (t : ℝ) * _ = t * _; rw [h2, zero_mul, zero_mul])⟩
    · rintro ⟨t, rfl⟩ g
      rw [sm, fix3]
  let K : {y : cross | ∀ g : Multiplicative (ZMod 3), g • y = y} ≃ₜ Ico (0 : ℝ) 1 :=
    { toFun := fun y => crossRead 3 y.1
      invFun := fun t => ⟨crossLeg 3 t, (fx _).2 ⟨t, rfl⟩⟩
      left_inv := fun y => by
        obtain ⟨t, ht⟩ := (fx y.1).1 y.2
        refine Subtype.ext ?_
        show crossLeg 3 (crossRead 3 y.1) = y.1
        rw [← ht, crossRead_leg]
      right_inv := fun t => crossRead_leg 3 t
      continuous_toFun := (crossRead_continuous 3).comp continuous_subtype_val
      continuous_invFun := (crossLeg_continuous 3).subtype_mk _ }
  refine ⟨hbas, M, H, fun g k t => ?_, fun g => leg_map _ H, fun g => ?_, ⟨K⟩, fun ν _ B hB => ⟨fun L => ?_⟩⟩
  · have h1 : H (Quot.mk _ (k, t)) = crossLeg k t := hH k t
    have h2 : H (Quot.mk _ (turns g.toAdd k, t)) = crossLeg (turns g.toAdd k) t := hH _ t
    rw [h1, h2, sm]
  · refine ⟨insert {0} (range fun k : Fin 4 => {p : Fin 2 ⊕ Fin 2 → ℝ | ∃ t : Ico (0 : ℝ) 1, 0 < (t : ℝ) ∧ p = Sum.elim (crossLeg k t).1 (crossLeg (turns g.toAdd k) t).1}), (finite_range _).insert _, ?_, ?_⟩
    · rintro B (rfl | ⟨k, rfl⟩)
      · refine ⟨Finset.univ.image X, ∅, ?_⟩
        ext p
        constructor
        · rintro rfl
          refine ⟨fun f hf => ?_, fun f hf => absurd hf (Finset.notMem_empty f)⟩
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hf
          exact aeval_X _ i
        · rintro ⟨h, -⟩
          exact funext fun i => (aeval_X p i).symm.trans (h _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      · exact segment_basic _ _
    · ext p
      constructor
      · rintro ⟨y, rfl⟩
        obtain ⟨k, t, rfl⟩ := cross_surj y
        rw [sm]
        rcases t.2.1.eq_or_lt with h | h
        · refine ⟨{0}, Or.inl rfl, ?_⟩
          rw [mem_singleton_iff]; funext i
          rcases i with i | i
          · show (t : ℝ) * _ = 0; rw [← h, zero_mul]
          · show (t : ℝ) * _ = 0; rw [← h, zero_mul]
        · exact ⟨_, Or.inr ⟨k, rfl⟩, t, h, rfl⟩
      · rintro ⟨B, rfl | ⟨k, rfl⟩, hp⟩
        · refine ⟨crossLeg 3 ⟨0, le_rfl, one_pos⟩, ?_⟩
          rw [sm, mem_singleton_iff.1 hp]; funext i
          rcases i with i | i
          · show (0 : ℝ) = 0 * _; rw [zero_mul]
          · show (0 : ℝ) = 0 * _; rw [zero_mul]
        · obtain ⟨t, -, rfl⟩ := hp
          exact ⟨crossLeg k t, by rw [sm]⟩
  · obtain ⟨V, fV, v, -, hv, ⟨T⟩⟩ := basic_is_named hB ⟨_, (L (K.symm ⟨0, le_rfl, one_pos⟩)).2⟩ 4 le_rfl 0
    exact (Examples.example_7_1.1 4 V v hv).2.false (T.trans (L.symm.trans K))

end NamelessShapes.PrintedSentences
