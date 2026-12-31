/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.RemarkTetrahedral

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

After Corollary 1.3: for each finite group without reflections there are infinitely many projectively unique polytopes

=== HAND PROOF
Printed (after Corollary 1.3): "For k=1 this gives projectively unique polytopes. [...] So for groups without reflections Corollary 1.3 adds to [CLS21, Corollary 1.2] that the polytopes can be chosen projectively unique, with as many vertices as we want."

1. `many`. Let d ≥ 4 and let G be a finite subgroup of O(d) without reflections. Let G act on a point S. Condition (1.1) holds, since G contains no reflection. Theorem D without marked faces gives for each N a d-polytope with more than N vertices, an isomorphism s from G to its group of automorphisms and one realization W. The space M(P) is a point, so each polytope with the faces of W is projectively equivalent to W with its names: W is projectively unique. The isometry g takes the vertex a of W to the vertex s(g)a of W, and by Corollary 1.2 the affine maps that take the set of the vertices of W onto itself are exactly the elements of G.
2. `infinitely_many`. Let N(0) = 0 and let N(n+1) be the number of the vertices of the polytope that step 1 gives for N(n). These numbers increase strictly. So the polytopes for N(0), N(1), ... have different numbers of vertices, and no two of them have isomorphic face lattices.

=== FIDELITY
G is a finite subgroup of O(d), d ≥ 4, and no element of G is a reflection in a hyperplane. "Infinitely many": a sequence of polytopes, no two of them with isomorphic face lattices. "With as many vertices as we want" is the theorem `many`: for each N there is such a polytope with more than N vertices. `ProjectivelyUnique` : each polytope with an isomorphic face lattice is the image of the polytope under a projective map that induces this isomorphism; so the realizations form one class with names. The theorem says more than the print: the group of the automorphisms is not only isomorphic to G, but the isometries in G induce it, and G is the group of all affine symmetries.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the text of the paper.
* `infinitely_many` STRONGER: the isometries of G induce the automorphisms, and G is the group of all affine symmetries.
-/

open Set Topology

namespace NamelessShapes.Remarks

open NamelessShapes.Challenge NamelessShapes.Solution

/-- The parts of the claim for one polytope `v` and the group `G ⊂ O(d)`: it is a projectively unique `d`-polytope, its realizations form one class with names, the isometries in `G` permute its vertices, and this gives an isomorphism `s` from `G` to the group of
its automorphisms; and the elements of `G` are the only affine maps that take the set of the vertices onto itself. -/
def IsUniqueWithGroup {d : ℕ} (G : Subgroup (O d)) {V : Type} (v : V → Fin d → ℝ) : Prop :=
  IsPolytope v ∧ ProjectivelyUnique v ∧ Nat.card (ShapeSpace v) = 1 ∧ (∃ s : G ≃* Aut v, ∀ (g : G) (a : V), (g : O d) (point (v a)) = point (v ((s g : Equiv.Perm V) a))) ∧
    ∀ T : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d), T '' Set.range (fun a => point (v a)) = Set.range (fun a => point (v a)) ↔ ∃ g : G, ∀ x, T x = (g : O d) x

/-- With more than `N` vertices. -/
theorem many {d : ℕ} (hd : 4 ≤ d) (G : Subgroup (O d)) [Finite G] (hG : ∀ g ∈ G, ¬ IsReflection g) (N : ℕ) : ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ), N < Fintype.card V ∧ IsUniqueWithGroup G v := by
  let S : Set (Fin 0 → ℝ) := Set.univ
  let aS : MulAction G S := { smul := fun _ y => y, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  let aJ : MulAction G Empty := { smul := fun _ y => y, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  have hb : ActsByBasicMaps G S := fun g => by
    refine ⟨continuous_subtype_val, Empty, inferInstance, fun _ => Empty.elim, continuous_const, ∅, ∅, ?_⟩
    ext x
    refine ⟨fun _ => ⟨fun f hf => absurd hf (Finset.notMem_empty f), fun f hf => absurd hf (Finset.notMem_empty f)⟩, fun _ => ⟨⟨0, trivial⟩, funext fun i => ?_⟩⟩
    rcases i with i | i | i
    exacts [i.elim0, i.elim, i.elim0]
  have hS : IsBasic S := ⟨∅, ∅, by ext x; simp [S]⟩
  obtain ⟨V, fV, v, s, Θ, W, e, h1, h2, H, -⟩ := theorem_D d hd G G.subtype G.subtype_injective (Fin 0) S hS ⟨0, trivial⟩ hb (fun _ g hg => absurd hg (hG _ g.2))
    Empty (fun _ j => j.elim) (fun _ => Empty) (fun _ => 0) (fun j => j.elim) (fun j => j.elim) (fun j => j.elim) (fun j => j.elim) (fun j => j.elim) (fun _ j => j.elim) (fun _ j => j.elim) (fun _ j => j.elim) (fun _ j => j.elim) N
  let y0 : S := ⟨0, trivial⟩
  have y1 : ∀ y : S, y = y0 := fun y => Subtype.ext (Subsingleton.elim _ _)
  have sv : Subsingleton (ShapeSpace v) := ⟨fun c c' => Θ.injective ((y1 _).trans (y1 _).symm)⟩
  let u := (W y0).1
  have hu : IsPolytope u := (W y0).2.1
  have F : ∀ Z : Set V, IsFace v Z ↔ IsFace u Z := fun Z => by have := (W y0).2.2 Z; rwa [Equiv.coe_refl, Set.image_id] at this
  have aut : Aut v = Aut u := by
    ext σ
    exact forall_congr' fun Z => by rw [F, F]
  -- one class
  have su : Subsingleton (ShapeSpace u) := by
    have lift : ∀ r : Realization u, IsPolytope r.1 ∧ IsCombIso v r.1 (Equiv.refl V) := fun r => ⟨r.2.1, fun Z => (F Z).trans (r.2.2 Z)⟩
    refine ⟨fun c c' => ?_⟩
    obtain ⟨r, rfl⟩ := Quot.exists_rep c
    obtain ⟨r', rfl⟩ := Quot.exists_rep c'
    exact Quot.sound ((cls_eq (v := v) (w := ⟨r.1, lift r⟩) (w' := ⟨r'.1, lift r'⟩)).1 (Subsingleton.elim _ _))
  have nu : Nonempty (ShapeSpace u) := ⟨cls ⟨u, hu, fun Z => by simp⟩⟩
  refine ⟨V, fV, u, h1, hu, unique_of_one_class hu su, Nat.card_eq_one_iff_unique.2 ⟨su, nu⟩, ⟨s.trans (MulEquiv.subgroupCongr aut), fun g a => ?_⟩, fun T => ?_⟩
  · have := H.isometry g y0 a
    rw [y1 (g • y0)] at this
    exact this
  · refine (corollary_1_2 G d G.subtype S V v s Θ W H y0 T).trans ⟨fun ⟨g, _, h⟩ => ⟨g, h⟩, fun ⟨g, h⟩ => ⟨g, y1 _, h⟩⟩

/-- **After Corollary 1.3.** Let `d ≥ 4` and let `G` be a finite subgroup of `O(d)` that contains no reflection. There are infinitely many projectively unique `d`-polytopes, no two with isomorphic face lattices, whose group of automorphisms is `G`. -/
theorem infinitely_many {d : ℕ} (hd : 4 ≤ d) (G : Subgroup (O d)) [Finite G] (hG : ∀ g ∈ G, ¬ IsReflection g) :
    ∃ (V : ℕ → Type) (_ : ∀ n, Fintype (V n)) (v : ∀ n, V n → Fin d → ℝ), (∀ n, IsUniqueWithGroup G (v n)) ∧ ∀ m n, m ≠ n → ∀ σ : V m ≃ V n, ¬ IsCombIso (v m) (v n) σ := by
  choose V fV P h1 h2 using many hd G hG
  let a : ℕ → ℕ := fun n => Nat.rec 0 (fun _ N => @Fintype.card (V N) (fV N)) n
  have mono : StrictMono a := strictMono_nat_of_lt_succ fun n => h1 (a n)
  refine ⟨fun n => V (a n), fun n => fV (a n), fun n => P (a n), fun n => h2 _, fun m n mn σ _ => mn ?_⟩
  have c : a (m + 1) = a (n + 1) := @Fintype.card_congr _ _ (fV (a m)) (fV (a n)) σ
  exact Nat.succ_injective (mono.injective c)

end NamelessShapes.Remarks
