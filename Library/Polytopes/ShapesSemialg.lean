/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.SemialgProj.Main
public import Library.FaceShapes.Face
public import Library.Classes.Lattice
public import Library.PerClass.Core
public import Library.Joint.Exist
public import Library.Face.Pu
public import Library.Classes.Uniqueness
public import Library.Classes.Model
public import Library.Universal.Main
public import Library.Classes.Main
public import Library.Restriction.Defs
public import Mathlib
public import Library.DimSix.Main
public import Library.Universal.Col
public import Library.Faces.Defs
public import Library.PerClass.Copy
public import Library.PerClass.Lay
public import Library.FaceShapes.Joint
public import Library.Restrict.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

PART 3. For the shapes of polytopes: rationally parametrized (`RegImage`, the word of Theorem D) = not empty and semialgebraic over ℚ; and Theorem D, D1, D2 with the word "semialgebraic".

(`proj_sa`) "w is a projective image of v, name by name" is a semialgebraic condition on (v, w): there are matrices A, B with A B = B A = 1 and numbers k_i > 0 with A (1, v_i) = k_i (1, w_i); project A, B, k away (Tarski and Seidenberg). (`regImage_iff`, "only if") X = {class of G(y) : y in S}. The realizations with class in X are the projective images of the G(y): the set {G(y)} is semialgebraic (image of a basic set under a regular map), so its closure under projective maps is semialgebraic by `proj_sa`. A projective image of a realization is a realization. ("if") The set of all realizations with class in X is semialgebraic and not empty, so by Part 1 it is the projection of one basic set T; the coordinates of a realization are coordinates of the point of T, so they are regular. R is a set of point lists. Take g in R; all members have the type g; use D1 and `regImage_iff`.

Notes on the statements. A set of lists of points of ℝ^j with names I is a subset of ℝ^(I × Fin j). `Full X` = the coordinates of ALL realizations of g with class in X. `regImage_iff`: X is rationally parametrized if and only if X is not empty and Full X is semialgebraic over ℚ. `regImage_iff_some`: it is enough that SOME semialgebraic set of realizations has exactly the classes X. `dobbins`: j ≥ 2, d ≥ j + 2, I finite, R any set of lists of points in ℝ^j with names I. There is a d-polytope v with a marked face e of dimension j so that R is the set of all j-polytopes that are, projectively and name by name, the marked face in SOME realization of v, if and only if R is not empty, its members are polytopes with one face lattice (by the names), R is closed under projective maps that respect the names, and R is semialgebraic over ℚ. The type of the face is not given in advance. `shapes_iff_semialg_joint` is the form for finitely many disjoint marked faces.

=== STATEMENTS
* proj_sa : Projective equivalence with names is a semialgebraic relation over ℚ
* sat_sa : The projective images of the members of a semialgebraic set, for finitely many lists at once
-/

/-! # Polytopes: shapes semialg

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.Sa

export PT4.G (Real)

end PT4.Sa

open MvPolynomial Module

namespace PT4.Sa

open PU6 (IsPolytope IsFace IsCombIso IsProjIso)

open PT4.G PT4.Fd PT4.GConv

/-- the list of points with these coordinates -/
def pts {I : Type} {j : ℕ} (z : I × Fin j → ℝ) : I → Fin j → ℝ := fun i a => z (i, a)

/-- the coordinates (1, v i) -/
def hom {j : ℕ} (x : Fin j → ℝ) : Option (Fin j) → ℝ := fun o => o.elim 1 x

theorem proj_iff_mat {I : Type} {j : ℕ} (v w : I → Fin j → ℝ) : IsProjIso v w (Equiv.refl I) ↔ ∃ (A B : Matrix (Option (Fin j)) (Option (Fin j)) ℝ) (k : I → ℝ), A * B = 1 ∧ B * A = 1 ∧
    ∀ i, 0 < k i ∧ ∀ a, ∑ b, A a b * hom (v i) b = k i * hom (w i) a := by
  let L : (Option (Fin j) → ℝ) ≃ₗ[ℝ] ℝ × (Fin j → ℝ) := LinearEquiv.piOptionEquivProd ℝ
  have hL : ∀ x : Fin j → ℝ, L (hom x) = (1, x) := fun x => rfl
  constructor
  · rintro ⟨g, k, h⟩
    let g' := (L.trans g).trans L.symm
    refine ⟨LinearMap.toMatrix' g'.toLinearMap, LinearMap.toMatrix' g'.symm.toLinearMap, k, ?_, ?_, fun i => ⟨(h i).1, fun a => ?_⟩⟩
    · rw [← LinearMap.toMatrix'_comp]; simp
    · rw [← LinearMap.toMatrix'_comp]; simp
    · have h1 : g' (hom (v i)) = k i • hom (w i) := by
        show L.symm (g (L (hom (v i)))) = _
        rw [hL, (h i).2, map_smul]
        congr 1
        rw [LinearEquiv.symm_apply_eq, hL]; rfl
      have h2 : (LinearMap.toMatrix' g'.toLinearMap).mulVec (hom (v i)) = g' (hom (v i)) := by
        rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']; rfl
      rw [h1] at h2
      exact congrFun h2 a
  · rintro ⟨A, B, k, h1, h2, h⟩
    let g' := Matrix.toLin'OfInv h2 h1
    refine ⟨(L.symm.trans g').trans L, k, fun i => ⟨(h i).1, ?_⟩⟩
    show L (g' (L.symm (1, v i))) = _
    have h3 : L.symm (1, v i) = hom (v i) := by rw [LinearEquiv.symm_apply_eq, hL]
    have h4 : g' (hom (v i)) = k i • hom (w i) := by
      ext a
      exact (h i).2 a
    rw [h3, h4, map_smul, hL]; rfl

theorem hom_poly {μ : Type} {j : ℕ} (x : μ → ℝ) (f : Fin j → μ) (a : Option (Fin j)) : aeval x (a.elim (1 : MvPolynomial μ ℚ) fun b => X (f b)) = hom (fun b => x (f b)) a := by
  cases a <;> simp [hom]

/-- projective equivalence with names is a semialgebraic relation over ℚ -/
theorem proj_sa (I : Type) [Finite I] (j : ℕ) :
    SemiAlg {x : (I × Fin j) ⊕ (I × Fin j) → ℝ | IsProjIso (pts fun p => x (Sum.inl p)) (pts fun p => x (Sum.inr p)) (Equiv.refl I)} := by
  classical
  let N := Option (Fin j)
  let κ := ((N × N) ⊕ (N × N)) ⊕ I
  let M := ((I × Fin j) ⊕ (I × Fin j)) ⊕ κ
  let a : N → N → MvPolynomial M ℚ := fun s t => X (Sum.inr (Sum.inl (Sum.inl (s, t))))
  let b : N → N → MvPolynomial M ℚ := fun s t => X (Sum.inr (Sum.inl (Sum.inr (s, t))))
  let k : I → MvPolynomial M ℚ := fun i => X (Sum.inr (Sum.inr i))
  let v : I → N → MvPolynomial M ℚ := fun i s => s.elim 1 fun c => X (Sum.inl (Sum.inl (i, c)))
  let w : I → N → MvPolynomial M ℚ := fun i s => s.elim 1 fun c => X (Sum.inl (Sum.inr (i, c)))
  have h1 : SemiAlg ((⋂ p : N × N, {x : M → ℝ | aeval x (∑ c, a p.1 c * b c p.2 - C ((1 : Matrix N N ℚ) p.1 p.2)) = 0}) ∩ (⋂ p : N × N, {x : M → ℝ | aeval x (∑ c, b p.1 c * a c p.2 - C ((1 : Matrix N N ℚ) p.1 p.2)) = 0}) ∩
      ((⋂ i : I, {x : M → ℝ | 0 < aeval x (k i)}) ∩ ⋂ p : I × N, {x : M → ℝ | aeval x (∑ c, a p.2 c * v p.1 c - k p.1 * w p.1 p.2) = 0})) :=
    ((SemiAlg.iInter fun _ => sa_zero _).inter (SemiAlg.iInter fun _ => sa_zero _)).inter ((SemiAlg.iInter fun _ => sa_pos _).inter (SemiAlg.iInter fun _ => sa_zero _))
  convert exists_sum κ h1 using 1
  ext x
  have hv : ∀ (y : κ → ℝ) i s, aeval (Sum.elim x y) (v i s) = hom (pts (fun p => x (Sum.inl p)) i) s := fun y i s => hom_poly (Sum.elim x y) (fun c => Sum.inl (Sum.inl (i, c))) s
  have hw : ∀ (y : κ → ℝ) i s, aeval (Sum.elim x y) (w i s) = hom (pts (fun p => x (Sum.inr p)) i) s := fun y i s => hom_poly (Sum.elim x y) (fun c => Sum.inl (Sum.inr (i, c))) s
  have h1' : ∀ s t : N, (((1 : Matrix N N ℚ) s t : ℚ) : ℝ) = (1 : Matrix N N ℝ) s t := fun s t => by simp only [Matrix.one_apply]; split_ifs <;> simp
  have mem : ∀ y : κ → ℝ, Sum.elim x y ∈ ((⋂ p : N × N, {x : M → ℝ | aeval x (∑ c, a p.1 c * b c p.2 - C ((1 : Matrix N N ℚ) p.1 p.2)) = 0}) ∩ (⋂ p : N × N, {x : M → ℝ | aeval x (∑ c, b p.1 c * a c p.2 - C ((1 : Matrix N N ℚ) p.1 p.2)) = 0}) ∩
      ((⋂ i : I, {x : M → ℝ | 0 < aeval x (k i)}) ∩ ⋂ p : I × N, {x : M → ℝ | aeval x (∑ c, a p.2 c * v p.1 c - k p.1 * w p.1 p.2) = 0})) ↔
      ((∀ p : N × N, ∑ c, y (Sum.inl (Sum.inl (p.1, c))) * y (Sum.inl (Sum.inr (c, p.2))) = (1 : Matrix N N ℝ) p.1 p.2) ∧ ∀ p : N × N, ∑ c, y (Sum.inl (Sum.inr (p.1, c))) * y (Sum.inl (Sum.inl (c, p.2))) = (1 : Matrix N N ℝ) p.1 p.2) ∧
        (∀ i, 0 < y (Sum.inr i)) ∧ ∀ p : I × N, ∑ c, y (Sum.inl (Sum.inl (p.2, c))) * hom (pts (fun q => x (Sum.inl q)) p.1) c = y (Sum.inr p.1) * hom (pts (fun q => x (Sum.inr q)) p.1) p.2 := fun y => by
    simp only [Set.mem_inter_iff, Set.mem_iInter]
    refine and_congr (and_congr (forall_congr' fun p => ?_) (forall_congr' fun p => ?_)) (and_congr (forall_congr' fun i => ?_) (forall_congr' fun p => ?_))
    · show aeval (Sum.elim x y) _ = 0 ↔ _
      simp only [map_sub, map_sum, map_mul, aeval_C, eq_ratCast, h1', sub_eq_zero, a, b, aeval_X, Sum.elim_inr]
    · show aeval (Sum.elim x y) _ = 0 ↔ _
      simp only [map_sub, map_sum, map_mul, aeval_C, eq_ratCast, h1', sub_eq_zero, a, b, aeval_X, Sum.elim_inr]
    · show 0 < aeval (Sum.elim x y) _ ↔ _
      simp only [k, aeval_X, Sum.elim_inr]
    · show aeval (Sum.elim x y) _ = 0 ↔ _
      simp only [map_sub, map_sum, map_mul, hv, hw, sub_eq_zero, a, k, aeval_X, Sum.elim_inr]
  show IsProjIso _ _ _ ↔ ∃ y : κ → ℝ, Sum.elim x y ∈ _
  simp only [mem]
  rw [proj_iff_mat]
  constructor
  · rintro ⟨A, B, K, h1, h2, h3⟩
    refine ⟨Sum.elim (Sum.elim (fun p => A p.1 p.2) fun p => B p.1 p.2) K, ⟨fun p => ?_, fun p => ?_⟩, fun i => ?_, fun p => ?_⟩
    · exact congrFun (congrFun h1 p.1) p.2
    · exact congrFun (congrFun h2 p.1) p.2
    · exact (h3 i).1
    · exact (h3 p.1).2 p.2
  · rintro ⟨y, ⟨h1, h2⟩, h3, h4⟩
    refine ⟨fun s t => y (Sum.inl (Sum.inl (s, t))), fun s t => y (Sum.inl (Sum.inr (s, t))), fun i => y (Sum.inr i), ?_, ?_, fun i => ⟨?_, fun s => ?_⟩⟩
    · ext s t; exact h1 (s, t)
    · ext s t; exact h2 (s, t)
    · exact h3 i
    · exact h4 (i, s)

/-- the projective images of the members of a semialgebraic set, for finitely many lists at once -/
theorem sat_sa {J : Type} [Finite J] {I : J → Type} [∀ k, Finite (I k)] {j : J → ℕ} {S : Set ((Σ k, I k × Fin (j k)) → ℝ)} (h : SemiAlg S) :
    SemiAlg {w : (Σ k, I k × Fin (j k)) → ℝ | ∃ z ∈ S, ∀ k, IsProjIso (pts fun p => z ⟨k, p⟩) (pts fun p => w ⟨k, p⟩) (Equiv.refl (I k))} := by
  have h1 : SemiAlg ({x : (Σ k, I k × Fin (j k)) ⊕ (Σ k, I k × Fin (j k)) → ℝ | (fun p => x (Sum.inr p)) ∈ S} ∩
      ⋂ k, {x : (Σ k, I k × Fin (j k)) ⊕ (Σ k, I k × Fin (j k)) → ℝ | IsProjIso (pts fun p => x (Sum.inr ⟨k, p⟩)) (pts fun p => x (Sum.inl ⟨k, p⟩)) (Equiv.refl (I k))}) :=
    (h.preimX Sum.inr).inter (SemiAlg.iInter fun k => (proj_sa (I k) (j k)).preimX (Sum.elim (fun p => Sum.inr ⟨k, p⟩) fun p => Sum.inl ⟨k, p⟩ : (I k × Fin (j k)) ⊕ (I k × Fin (j k)) → (Σ k, I k × Fin (j k)) ⊕ (Σ k, I k × Fin (j k))))
  convert exists_sum _ h1 using 1
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Sum.elim_inl, Sum.elim_inr]

/-! ## Lists of shapes -/
/-- the coordinates of ALL lists of realizations with the list of classes in X -/
def FullL {J : Type} {I : J → Type} {j : J → ℕ} {g : ∀ k, I k → Fin (j k) → ℝ} (X : Set (∀ k, Cls (g k))) : Set ((Σ k, I k × Fin (j k)) → ℝ) :=
  {z | ∃ w : ∀ k, Real (g k), (fun k => cl (w k)) ∈ X ∧ ∀ k, (w k).1 = pts fun p => z ⟨k, p⟩}

end PT4.Sa
