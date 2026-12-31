/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.ShapeSpacesAndBasicSets
public import NamelessShapes.ShortProofs.WeakSystems

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The number q(X), and fixed points of basic maps

HAND PROOF. (`rank_le_dimension`) The space |K| - |L| is given by equations, at most dim K weak inequalities g_j ≥ 0 and one strict inequality (`complex_system`). The double cover with the coordinates z_j, z_j^2 = g_j, is a basic set S, and the group (Z/2)^n acts on S by the signs of the z_j. The orbit space is |K| - |L| (`sign_quotient`).
(`interval_rank`) [0,1] is given by x (1 - x) ≥ 0, so it is a quotient by a group of order two. If it were a quotient by the group with one element, it would be homeomorphic to a basic set, so to a shape space with names. Theorem B (i) excludes this.
(`fixed_points_basic`) By Lemma 2.2 we may assume that the group permutes the coordinates. Then the fixed points are given by the additional equations x_(g i) = x_i.

STATEMENTS.
* `rank_le_dimension` : for a complex K of dimension at most n and a subcomplex L with |K| ≠ |L| the number q(X) of X = |K| - |L| is defined and is at most n.
* `interval_rank` : q([0,1]) = 1.
* `fixed_points_basic` : if a finite group acts on a basic set by basic maps, then for each subgroup the set of the points that it fixes is homeomorphic to a basic set.
* `basic_maps_fixed_points` : the same for the common fixed points of finitely many basic maps from a basic set to itself.

FIDELITY. (Z/2)^r is the group `Fin r → ℤˣ`, the signs with multiplication. `IsSignQuotient X r` says that X is homeomorphic to S/(Z/2)^r for a basic set S and an action by basic maps. `leastRank X` is the least such r. In Lean the least element of the empty set is 0; so each theorem also says that such an r exists. No published theorem is a hypothesis.
Reader verdict (an AI reader who compared the Lean statement with the printed sentences and did not see the proof; `CORRESPONDENCE.md` has the entry, `Readings/README.md` the list): `rank_le_dimension`, `interval_rank` FAITHFUL. `fixed_points_basic`, `basic_maps_fixed_points` FAITHFUL ON A SMALLER SCOPE: "some basic maps" is a finite family of maps.
-/

open Set Topology MvPolynomial

namespace NamelessShapes.PrintedSentences

open NamelessShapes.Challenge NamelessShapes.Solution

/-- X is homeomorphic to S/(Z/2)^r for a basic set S on which (Z/2)^r acts by basic maps. -/
def IsSignQuotient (X : Type) [TopologicalSpace X] (r : ℕ) : Prop :=
  ∃ (ν : Type) (_ : Finite ν) (S : Set (ν → ℝ)) (_ : MulAction (Fin r → ℤˣ) S), IsBasic S ∧ ActsByBasicMaps (Fin r → ℤˣ) S ∧ Nonempty (X ≃ₜ OrbitSpace (Fin r → ℤˣ) S)

/-- The number q(X): the least r such that X is homeomorphic to S/(Z/2)^r for a basic set S and an action by basic maps. -/
noncomputable def leastRank (X : Type) [TopologicalSpace X] : ℕ := sInf {r | IsSignQuotient X r}

/-- A set that is given by equations, k weak inequalities and strict inequalities is a quotient by (Z/2)^k.
HAND PROOF. This is `sign_quotient`; the signs act by polynomial maps. -/
theorem weak_is_quotient {ν : Type} [Finite ν] {k : ℕ} (E : Finset (MvPolynomial ν ℚ)) (g : Fin k → MvPolynomial ν ℚ) (P : Finset (MvPolynomial ν ℚ)) :
    IsSignQuotient (PT4.Cor.Sol E g P) k := by
  let a := PT4.Cor.flip E g P
  obtain ⟨h⟩ := Short4.A.sign_quotient E g P
  refine ⟨ν ⊕ Fin k, inferInstance, PT4.Cor.Rt E g P, a, PT4.Cor.Rt_basic E g P, fun u => ?_, ⟨h.symm⟩⟩
  exact PT4.Cor.poly_basic (PT4.Cor.Rt_basic E g P) (Sum.elim (fun i => X (.inl i)) fun j => C ((u j : ℤ) : ℚ) * X (.inr j)) fun y i => by
    rcases i with i | j
    · simp; rfl
    · simp; rfl

/-- **After Question 9.2: q(X) ≤ dim K.** Let K be a complex of dimension at most n and L a subcomplex with |K| ≠ |L|. Then X = |K| - |L| is homeomorphic to S/(Z/2)^n for a basic set S and an action by basic maps, and so q(X) ≤ n.
HAND PROOF. See the head of the file. -/
theorem rank_le_dimension {ι : Type} [Fintype ι] (K L : Set (Finset ι)) (n : ℕ) (hK : IsComplex K) (hL : IsComplex L) (hd : ∀ F ∈ K, F.card ≤ n + 1) :
    IsSignQuotient (space K \ space L : Set (ι → ℝ)) n ∧ leastRank (space K \ space L : Set (ι → ℝ)) ≤ n := by
  have h : IsSignQuotient (space K \ space L : Set (ι → ℝ)) n := by
    have e : PT4.Cor.Sol (PT4.Cor.cE K) (PT4.Cor.cg n) (PT4.Cor.cP K L) = space K \ space L := Short4.A.complex_system K L n hK hL hd
    rw [← e]; exact weak_is_quotient _ _ _
  exact ⟨h, Nat.sInf_le h⟩

/-- **After Question 9.2: q([0,1]) = 1.**
HAND PROOF. See the head of the file. -/
theorem interval_rank : IsSignQuotient (Icc (0 : ℝ) 1) 1 ∧ leastRank (Icc (0 : ℝ) 1) = 1 := by
  have h1 : IsSignQuotient (Icc (0 : ℝ) 1) 1 := by
    obtain ⟨ν, fν, S, a, hS, hb, ⟨H⟩⟩ := weak_is_quotient (ν := Fin 1) (k := 1) ∅ (fun _ => X 0 * (1 - X 0)) ∅
    let K : Icc (0 : ℝ) 1 ≃ₜ PT4.Cor.Sol (ν := Fin 1) (k := 1) ∅ (fun _ => X 0 * (1 - X 0)) ∅ :=
      { toFun := fun t => ⟨fun _ => t, by simp, fun _ => by simpa using mul_nonneg t.2.1 (sub_nonneg.2 t.2.2), by simp⟩
        invFun := fun x => ⟨x.1 0, by
          have := x.2.2.1 0
          simp only [map_mul, map_sub, map_one, aeval_X] at this
          constructor <;> nlinarith [sq_nonneg (x.1 0)]⟩
        left_inv := fun _ => rfl
        right_inv := fun x => Subtype.ext (funext fun i => by rw [Subsingleton.elim i 0])
        continuous_toFun := by fun_prop
        continuous_invFun := by
          refine Continuous.subtype_mk ?_ _
          exact (continuous_apply (0 : Fin 1)).comp continuous_subtype_val }
    exact ⟨ν, fν, S, a, hS, hb, ⟨K.trans H⟩⟩
  have h0 : ¬ IsSignQuotient (Icc (0 : ℝ) 1) 0 := by
    rintro ⟨ν, fν, S, a, hS, hb, ⟨H⟩⟩
    obtain ⟨y, -⟩ := Quot.exists_rep (H ⟨0, by simp⟩)
    obtain ⟨V, fV, v, -, hv, ⟨T⟩⟩ := (odd_actions (Fin 0 → ℤˣ) ν S hS hb (Or.inl fun g _ _ => Subsingleton.elim g 1)).2 ⟨y.1, y.2⟩ 4 le_rfl 0
    exact ((theorem_B 1 le_rfl).2.1 4 V v hv).false (T.trans H.symm)
  refine ⟨h1, le_antisymm (Nat.sInf_le h1) (Nat.one_le_iff_ne_zero.2 fun h => ?_)⟩
  have := Nat.sInf_mem (s := {r | IsSignQuotient (Icc (0 : ℝ) 1) r}) ⟨1, h1⟩
  rw [show sInf {r | IsSignQuotient (Icc (0 : ℝ) 1) r} = 0 from h] at this
  exact h0 this

/-- **After Question 9.14: the condition on the fixed points is necessary.** Let a finite group G act on a basic set S by basic maps. For each subgroup H of G the set of the points of S that H fixes is homeomorphic to a basic set.
HAND PROOF. By Lemma 2.2 there is an equivariant homeomorphism from S to a basic set on which G permutes the coordinates. The fixed points of H are given there by the additional equations x_(g i) = x_i for g in H. -/
theorem fixed_points_basic {G : Type} [Group G] [Finite G] {ν : Type} [Finite ν] {S : Set (ν → ℝ)} [MulAction G S] (hb : ActsByBasicMaps G S) (H : Subgroup G) :
    ∃ (κ : Type) (_ : Finite κ) (R : Set (κ → ℝ)), IsBasic R ∧ Nonempty ({y : S | ∀ g ∈ H, g • y = y} ≃ₜ R) := by
  classical
  obtain ⟨st, fst, T, π, f, t1, -, -, t4, -, -⟩ := PL.N1.lem_model_types (S := S) hb 0 isAlgebraic_zero
  let R : Set (st → ℝ) := T ∩ {x | ∀ p : H × st, x ∈ {x : st → ℝ | x p.2 = x ((π p.1.1).symm p.2)}}
  have hR : IsBasic R := PT4.Equi.Basic.inter t1 (PT4.Equi.Basic.iInter fun p : H × st => ⟨{X p.2 - X ((π p.1.1).symm p.2)}, ∅, by ext x; simp [sub_eq_zero]⟩)
  have mem : ∀ y : S, (∀ g ∈ H, g • y = y) ↔ (f y).1 ∈ R := fun y => by
    constructor
    · intro h
      refine ⟨(f y).2, fun p => ?_⟩
      show (f y).1 p.2 = _
      rw [← t4, h _ p.1.2]
    · rintro ⟨-, h⟩ g hg
      refine f.injective (Subtype.ext (funext fun i => ?_))
      rw [t4]; exact (h (⟨g, hg⟩, i)).symm
  exact ⟨st, fst, R, hR, ⟨{
    toFun := fun y => ⟨(f y.1).1, (mem y.1).1 y.2⟩
    invFun := fun x => ⟨f.symm ⟨x.1, x.2.1⟩, (mem _).2 (by rw [f.apply_symm_apply]; exact x.2)⟩
    left_inv := fun y => Subtype.ext (f.symm_apply_apply y.1)
    right_inv := fun x => Subtype.ext (by show (f (f.symm _)).1 = x.1; rw [f.apply_symm_apply])
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }⟩⟩

/-- **The same for any finite list of basic maps, without a group.** Let f_j be finitely many basic maps from a basic set S to itself. The set of the points of S that all f_j fix is homeomorphic to a basic set.
HAND PROOF. Let e_j be the auxiliary coordinates of f_j. The points (y, (e_j(y))_j) with f_j(y) = y for all j are the points (y, (z_j)_j) with y in S for which each (y, z_j, y) is in the basic set of f_j. So they form a basic set, and the projection to y is a homeomorphism. -/
theorem basic_maps_fixed_points {ν : Type} [Finite ν] {S : Set (ν → ℝ)} (hS : IsBasic S) {J : Type} [Finite J] (f : J → S → S) (hf : ∀ j, IsBasicMap (S := S) fun y => ((f j y : S) : ν → ℝ)) :
    ∃ (κ : Type) (_ : Finite κ) (R : Set (κ → ℝ)), IsBasic R ∧ Nonempty ({y : S | ∀ j, f j y = y} ≃ₜ R) := by
  choose fc κ fκ e ec B using hf
  let u : ∀ j, ν ⊕ (κ j ⊕ ν) → ν ⊕ (Σ j, κ j) := fun j => Sum.elim .inl (Sum.elim (fun k => .inr ⟨j, k⟩) .inl)
  let Gr : ∀ j, Set (ν ⊕ (κ j ⊕ ν) → ℝ) := fun j => range fun y : S => (Sum.elim y.1 (Sum.elim (e j y) (f j y).1) : ν ⊕ (κ j ⊕ ν) → ℝ)
  let R : Set (ν ⊕ (Σ j, κ j) → ℝ) := {x | (fun i => x (.inl i)) ∈ S} ∩ {x | ∀ j, x ∈ {x : ν ⊕ (Σ j, κ j) → ℝ | (fun i => x (u j i)) ∈ Gr j}}
  have hR : IsBasic R := PT4.Equi.Basic.inter (PT4.Equi.Basic.pull hS _) (PT4.Equi.Basic.iInter fun j => PT4.Equi.Basic.pull (B j) (u j))
  have uu : ∀ (y : S) j, (fun i => (Sum.elim y.1 (fun p : Σ j, κ j => e p.1 y p.2) : ν ⊕ (Σ j, κ j) → ℝ) (u j i)) = Sum.elim y.1 (Sum.elim (e j y) y.1) := fun y j => by
    funext i; rcases i with i | i | i <;> rfl
  have back : ∀ x ∈ R, ∀ h : (fun i => x (.inl i)) ∈ S, (∀ j, f j ⟨_, h⟩ = ⟨_, h⟩) ∧ ∀ j k, e j ⟨_, h⟩ k = x (.inr ⟨j, k⟩) := by
    intro x hx h
    have key : ∀ j, f j ⟨_, h⟩ = ⟨_, h⟩ ∧ ∀ k, e j ⟨_, h⟩ k = x (.inr ⟨j, k⟩) := fun j => by
      obtain ⟨y, hy⟩ := hx.2 j
      have e1 : y = ⟨_, h⟩ := Subtype.ext (funext fun i => congrFun hy (.inl i))
      rw [← e1]
      refine ⟨Subtype.ext (funext fun i => ?_), fun k => congrFun hy (.inr (.inl k))⟩
      exact (congrFun hy (.inr (.inr i))).trans (congrFun hy (.inl i)).symm
    exact ⟨fun j => (key j).1, fun j => (key j).2⟩
  exact ⟨ν ⊕ (Σ j, κ j), inferInstance, R, hR, ⟨{
    toFun := fun y => ⟨Sum.elim y.1.1 fun p => e p.1 y.1 p.2, y.1.2, fun j => ⟨y.1, by
      show _ = fun i => (Sum.elim y.1.1 (fun p : Σ j, κ j => e p.1 y.1 p.2) : ν ⊕ (Σ j, κ j) → ℝ) (u j i)
      rw [uu]; show Sum.elim y.1.1 (Sum.elim (e j y.1) (f j y.1).1) = _
      rw [y.2 j]⟩⟩
    invFun := fun x => ⟨⟨_, x.2.1⟩, (back x.1 x.2 x.2.1).1⟩
    left_inv := fun y => rfl
    right_inv := fun x => Subtype.ext (funext fun i => by
      rcases i with i | ⟨j, k⟩
      · rfl
      · exact (back x.1 x.2 x.2.1).2 j k)
    continuous_toFun := by
      refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
      rcases i with i | ⟨j, k⟩
      · exact (continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val)
      · exact (continuous_apply k).comp ((ec j).comp continuous_subtype_val)
    continuous_invFun := by
      refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun i => ?_) _) _
      exact (continuous_apply (Sum.inl i : ν ⊕ (Σ j, κ j))).comp continuous_subtype_val }⟩⟩

end NamelessShapes.PrintedSentences
