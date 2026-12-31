/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.ShapeSpacesAndBasicSets
public import NamelessShapes.FigureOne

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# In Figure 1 only the centre of the star has a projective symmetry of order two

SOURCE. The paper, after Corollary 6.7: "The condition on the centre is needed: in Figure 1 the whole space on the right is an open neighbourhood of each of its points, but only the centre is the class of a realization with such a symmetry."

HAND PROOF. Let P be the 4-polytope of the figure. It has exactly one automorphism σ other than the identity. Let w be a realization and s ≠ 1 a permutation of the names that is induced by a projective map of w to itself. Such a map takes faces to faces, so s is an automorphism of P, and s = σ.
The realization σw, with (σw)_(σa) = w_a, is then projectively equivalent to w with names. So σ fixes the class of w with names. By the caption of the figure (`figure_one`) σ fixes only the centre of the star with six legs, and the map that forgets the names takes this centre to the centre of the star with three legs.
Conversely let p be the centre of the star with three legs, and let w be a realization in p. The class of w with names is a point with the parameter 0, so it is the centre of the star with six legs, and σ fixes it. So a projective map of w to itself induces σ, and σσ = 1 because σσ is an automorphism, and σσ = σ would give σ = 1.
So exactly one class without names is symmetric. Now let H be any homeomorphism from the space without names to the star with three legs. By `odd_star_symmetry`, with the whole space as the neighbourhood, the point that H takes to the centre is symmetric. So it is this one class.
The star has points other than the centre. The whole space is open, and H is a homeomorphism from it to the star.

STATEMENTS.
* `HasSymmetryOfOrderTwo p` : p is the class without names of a realization w with a projective symmetry of order two: a permutation s ≠ 1 of the names with s s = 1 that is induced by a projective map of w to itself.
* `only_the_centre` : (1) for each N there is a 4-polytope of the figure with more than N vertices. (2) For each such polytope the space without names is homeomorphic to the star with three legs. For each homeomorphism H of this kind: the whole space is an open neighbourhood of each of its points and is a star with three legs; a point p is the class of a realization with a projective symmetry of order two if and only if H(p) is the centre; and there is a point that is not such a class.
* `only_the_identity` : at the other points the realizations have no projective symmetry of finite order except the identity; each projective symmetry induces the identity on the vertices.

FIDELITY. "The polytope of the figure" is `Figure.IsProofPolytope`, as in the theorem `Figure.figure_one` on the caption: each polytope that the proof of Theorem C can give for the star with three legs. The spaces are those of `Challenge.lean`. The centre is the common point with the parameter 0 of the legs.
The printed word "only" is one direction of (2). The other direction is the printed claim that the centre is such a class. No hypothesis is added, and no published theorem is a hypothesis.
Reader verdict (an AI reader who compared the Lean statement with the printed sentences and did not see the proof; `CORRESPONDENCE.md` has the entry, `Readings/README.md` the list): `only_the_centre` FAITHFUL. `only_the_identity` is not printed; it says that the permutation of the vertices is the identity, and nothing on a map of infinite order that fixes each vertex.
-/

open Set Topology

namespace NamelessShapes.PrintedSentences

open NamelessShapes.Challenge NamelessShapes.Figure

/-- p is the class without names of a realization w with a projective symmetry of order two: a permutation s ≠ 1 of the names with s s = 1 that is induced by a projective map of w to itself. -/
def HasSymmetryOfOrderTwo {V : Type} {d : ℕ} {v : V → Fin d → ℝ} (p : ShapeSpace₀ v) : Prop :=
  ∃ (w : Realization v) (s : Equiv.Perm V), cls₀ w = p ∧ s ≠ 1 ∧ s * s = 1 ∧ IsProjIso w.1 w.1 s

/-- An automorphism σ fixes the class with names of w if and only if a projective map of w to itself induces σ.
HAND PROOF. If g takes (1, w_a) to a positive multiple of (1, w_(σa)), then it takes (1, (σw)_b) to a positive multiple of (1, w_b), for b = σa. The converse is the same calculation. -/
theorem fixes_class {V : Type} {d : ℕ} {v : V → Fin d → ℝ} (w : Realization v) (σ : Equiv.Perm V) (hσ : IsCombIso v v σ) :
    ∃ w' : Realization v, IsRenamed σ w w' ∧ (cls w' = cls w ↔ IsProjIso w.1 w.1 σ) := by
  let τ : PT4.Grp.combAut v := ⟨σ, hσ⟩
  have ren : ∀ a, (PT4.Cor.rn τ w).1 (σ a) = w.1 a := fun a => PT4.Cor.rn_apply τ w a
  refine ⟨PT4.Cor.rn τ w, ren, fun h => ?_, fun ⟨g, k, hk⟩ => ?_⟩
  · have h1 : IsProjIso (PT4.Cor.rn τ w).1 w.1 (Equiv.refl V) := PT4.G.cl_eq.1 (show PT4.G.cl (PT4.Cor.rn τ w) = PT4.G.cl w from h)
    exact Reflections.fixed_iso w τ (PT4.G.cl_eq.2 h1)
  · refine Quot.sound ⟨g, fun b => k (σ.symm b), fun b => ⟨(hk _).1, ?_⟩⟩
    have h2 := (hk (σ.symm b)).2
    have h3 := ren (σ.symm b)
    rw [Equiv.apply_symm_apply] at h2 h3
    rw [h3]; exact h2

/-- Only the centre of the star with six legs goes to the centre of the star with three legs. -/
theorem fold_centre (q : Star 6) : fold q = pt 0 o ↔ q = centre := by
  obtain ⟨k, t⟩ := q
  constructor
  · intro h
    have h1 : (t : ℝ) = 0 := congrArg par h
    exact pt_centre k 0 h1
  · intro h
    rw [h]; rfl

/-- In the figure: a projective symmetry other than the identity occurs only at the centre.
HAND PROOF. See the head of the file. -/
theorem symmetry_at_centre {V : Type} {v : V → Fin 4 → ℝ} {σ : Equiv.Perm V} {Θ₆ : ShapeSpace v ≃ₜ Star 6} {Θ₃ : ShapeSpace₀ v ≃ₜ Star 3} (h : IsFigureOne v σ Θ₆ Θ₃)
    (w : Realization v) (s : Equiv.Perm V) (hs : s ≠ 1) (hw : IsProjIso w.1 w.1 s) : Θ₃ (cls₀ w) = pt 0 o := by
  have h1 : IsCombIso v v s := by
    have := PT4.G.comb_trans w.2.2 (PT4.G.comb_trans (PT4.G.proj_comb' hw) (PT4.G.comb_symm w.2.2))
    exact this
  obtain rfl : s = σ := ((h.automorphisms s).1 h1).resolve_left hs
  obtain ⟨w', r, e⟩ := fixes_class w s h1
  rw [h.forget, fold_centre]
  exact (h.fixes w w' r).1 (e.2 hw)

/-- In the figure: a class without names is the class of a realization with a projective symmetry of order two if and only if it is the centre.
HAND PROOF. See the head of the file. -/
theorem symmetric_iff {V : Type} {v : V → Fin 4 → ℝ} {σ : Equiv.Perm V} {Θ₆ : ShapeSpace v ≃ₜ Star 6} {Θ₃ : ShapeSpace₀ v ≃ₜ Star 3} (h : IsFigureOne v σ Θ₆ Θ₃)
    (p : ShapeSpace₀ v) : HasSymmetryOfOrderTwo p ↔ Θ₃ p = pt 0 o := by
  constructor
  · rintro ⟨w, s, rfl, h1, -, h2⟩
    exact symmetry_at_centre h w s h1 h2
  · obtain ⟨w, rfl⟩ := Quot.exists_rep p
    intro hp
    have hσ : IsCombIso v v σ := (h.automorphisms σ).2 (Or.inr rfl)
    have h2 : σ * σ = 1 := by
      have hm : IsCombIso v v (σ * σ) := (Aut v).mul_mem hσ hσ
      refine ((h.automorphisms _).1 hm).resolve_right fun e => h.ne_one ?_
      exact mul_eq_left.1 e
    obtain ⟨w', r, e⟩ := fixes_class w σ hσ
    refine ⟨w, σ, rfl, h.ne_one, h2, e.1 ((h.fixes w w' r).2 ?_)⟩
    rw [← fold_centre, ← h.forget]; exact hp

/-- For each homeomorphism from the space without names to the star with three legs the symmetric class is the centre.
HAND PROOF. See the head of the file. -/
theorem symmetric_iff_any {V : Type} [Finite V] {v : V → Fin 4 → ℝ} (hv : IsPolytope v) {σ : Equiv.Perm V} {Θ₆ : ShapeSpace v ≃ₜ Star 6} {Θ₃ : ShapeSpace₀ v ≃ₜ Star 3} (h : IsFigureOne v σ Θ₆ Θ₃)
    (H : ShapeSpace₀ v ≃ₜ Star 3) (p : ShapeSpace₀ v) : HasSymmetryOfOrderTwo p ↔ H p = pt 0 o := by
  have c : HasSymmetryOfOrderTwo (H.symm (pt 0 o)) := by
    obtain ⟨w, s, h1, -, h2, h3, h4, -⟩ := odd_star_symmetry hv (m := 3) (by decide) (H.symm (pt 0 o)) univ isOpen_univ (mem_univ _) ((Homeomorph.Set.univ _).trans H)
      ⟨0, H.apply_symm_apply _⟩
    exact ⟨w, s, h1, h2, h3, h4⟩
  have c' := (symmetric_iff h _).1 c
  rw [symmetric_iff h]
  exact ⟨fun e => by rw [Θ₃.injective (e.trans c'.symm), H.apply_symm_apply], fun e => by rw [← c', ← e, H.symm_apply_apply]⟩

/-- **The sentence after Corollary 6.7 on Figure 1.** (1) For each N there is a 4-polytope of the figure with more than N vertices. (2) Let v be such a polytope. Its space without names is homeomorphic to the star with three legs. For each homeomorphism H from the one to the other the following holds.
The whole space is an open neighbourhood of each of its points, and it is a star with three legs. A point p is the class of a realization with a projective symmetry of order two if and only if H(p) is the centre. There is a point that is not such a class.
HAND PROOF. See the head of the file. -/
theorem only_the_centre :
    (∀ N : ℕ, ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ) (s : ℤˣ ≃* Aut v) (Θ : ShapeSpace v ≃ₜ cover), N < Fintype.card V ∧ IsProofPolytope v s Θ) ∧
    ∀ (V : Type) [Finite V] (v : V → Fin 4 → ℝ) (s : ℤˣ ≃* Aut v) (Θ : ShapeSpace v ≃ₜ cover), IsProofPolytope v s Θ →
      Nonempty (ShapeSpace₀ v ≃ₜ Star 3) ∧
      ∀ H : ShapeSpace₀ v ≃ₜ Star 3,
        (∀ p : ShapeSpace₀ v, ∃ U : Set (ShapeSpace₀ v), U = univ ∧ IsOpen U ∧ p ∈ U ∧ Nonempty (U ≃ₜ Star 3)) ∧
        (∀ p : ShapeSpace₀ v, HasSymmetryOfOrderTwo p ↔ H p = pt 0 o) ∧
        ∃ p : ShapeSpace₀ v, ¬ HasSymmetryOfOrderTwo p := by
  refine ⟨figure_one.1, fun V _ v s Θ h => ?_⟩
  obtain ⟨Θ₆, Θ₃, F⟩ := figure_one_of_proof h
  refine ⟨⟨Θ₃⟩, fun H => ⟨fun p => ⟨univ, rfl, isOpen_univ, mem_univ p, ⟨(Homeomorph.Set.univ _).trans H⟩⟩, symmetric_iff_any h.polytope F H, H.symm (pt 0 ⟨1 / 2, by norm_num, by norm_num⟩), fun q => ?_⟩⟩
  have q1 := (symmetric_iff_any h.polytope F H _).1 q
  rw [H.apply_symm_apply] at q1
  have q2 : (1 / 2 : ℝ) = 0 := congrArg par q1
  norm_num at q2

/-- **More than the print.** In the figure a realization whose class without names is not the centre has no projective symmetry except the identity, of any order.
HAND PROOF. See the head of the file. -/
theorem only_the_identity (V : Type) [Finite V] (v : V → Fin 4 → ℝ) (s : ℤˣ ≃* Aut v) (Θ : ShapeSpace v ≃ₜ cover) (h : IsProofPolytope v s Θ) (H : ShapeSpace₀ v ≃ₜ Star 3)
    (w : Realization v) (hw : H (cls₀ w) ≠ pt 0 o) (τ : Equiv.Perm V) (hτ : IsProjIso w.1 w.1 τ) : τ = 1 := by
  obtain ⟨Θ₆, Θ₃, F⟩ := figure_one_of_proof h
  by_contra n
  exact hw ((symmetric_iff_any h.polytope F H _).1 ((symmetric_iff F _).2 (symmetry_at_centre F w τ n hτ)))

end NamelessShapes.PrintedSentences
