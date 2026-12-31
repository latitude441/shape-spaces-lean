/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.ReversedLine

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Reversed lines through all shapes that a mirror fixes, at once

=== HAND PROOF
Let T be the affine reflection, s its permutation of the names and h the affine form of its mirror. Then s is an automorphism of the face lattice.
(1) If there are not two vertices above the mirror, or not two plus facets, then (i) or (ii) of Theorem 8.1 holds for s: `one_or_facet` and `ends_of` in `ReversedLine.lean`, with the hand proof "The exceptions" there. Since neither (i) nor (ii) holds, the mirror is no exception (`PT4.Fl.NoExc`).
(2) `PT4.Fl.nTop` in the same file gives the closed embedding F of Fix(s) x R into M(P) with F(c,0) = c and s F(c,t) = F(c,-t). Its hand proof is in the header of that file: take the slack matrix N of the class c that s keeps, split it into N = A + D, where s keeps the rows of A and changes the sign of the rows of D;
the matrix D has rank one, D = xi eps; multiply the negative entries of xi by exp t and the positive entries of eps by exp(-t). The new matrix has the same zeros and rank at most d+1, so it is a slack matrix of a class F(c,t). The number exp t is a quotient of entries and of factors that the new matrix determines, so F is injective and proper.
(3) The rest is a change of words: the action of s on the classes is `cls x` to `cls x'` for x' = s x, and c is a fixed class exactly if `cls x' = c` for each x in c.

=== FIDELITY
* `reversed_lines_fixed`: the words polytope, realization, class, shape space with names, automorphism, affine reflection and facet are those of `Challenge.lean`. `IsRenamed s x x'` says that x' = s x. For each x there is exactly one such x' (`exists_renamed` in `Solution.lean`), because s is an automorphism, which is the first clause of the conclusion.
* `FixedShapes v s` is the set M(P)^s of the classes that s fixes, with the topology of a subspace. "A homeomorphism from M(P)^s x R onto a closed subset of M(P)" is `Topology.IsClosedEmbedding`. `IsExchange v s` is "(i) or (ii) of Theorem 8.1".
* The hypothesis `d >= 1` is not needed: it follows, because there is an affine reflection.
* The set M(P)^s is not empty: it contains the class of the realization w.
* No cited theorem is a hypothesis.
* The Lean statement was read alone, without comments, proofs and the printed text, and then compared with the print, by AI readers: SAME.

=== STATEMENTS
`reversed_lines_fixed`
-/

open Module

namespace NamelessShapes.Reflections

open PU6 (IsPolytope IsFace IsCombIso IsProjIso)
open PT4Fin (Eh hom)
open PT4.G (Real Cls cl)
open PT4.MirC
open PT4.M4
open PT4.Grp (combAut)
open PL.N1 hiding IsAffineReflection
open NamelessShapes.Challenge (IsAffineReflection IsRenamed ShapeSpace Realization cls Aut)

/-- `M(P)^s`: the classes with names that the permutation `s` fixes. The class of `s x` is `c` for each realization `x` in the class `c`. -/
def FixedShapes {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (s : Equiv.Perm V) : Set (ShapeSpace v) :=
  {c | ∀ x x' : Realization v, cls x = c → IsRenamed s x x' → cls x' = c}

/-- For an automorphism `s` that is an involution, `FixedShapes v s` is the set of the fixed points of the action of `s` on the classes. Hand proof: `x' = s x` is the only realization with `IsRenamed s x x'`. -/
theorem fixedShapes_eq {V : Type} {d : ℕ} {v : V → Fin d → ℝ} {s : Equiv.Perm V} (hs : IsCombIso v v s) (h2 : ∀ i, s (s i) = i) : FixedShapes v s = PT4.Fl.Fix hs := by
  have ren : ∀ x x' : Real v, IsRenamed s x x' → cl x' = PT4.W10.act hs (cl x) := fun x x' h => by
    rw [PT4.Fl.act_cl]
    refine congrArg cl (Subtype.ext (funext fun i => ?_))
    have := h (s i); rw [h2] at this; exact this
  ext c
  constructor
  · intro h
    obtain ⟨x, rfl⟩ := PT4.G.cl_surj c
    have r : IsRenamed s x (PT4.W10.ren hs x) := fun a => congrArg x.1 (h2 a)
    exact h x _ rfl r
  · intro h x x' hx r
    have hx : cl x = c := hx
    show cl x' = c
    rw [ren x x' r, hx]; exact h

/-- The theorem in the words of the library. Hand proof: (1) and (2) of the header. -/
theorem fixed_core (d : ℕ) (V : Type) [Finite V] (v : V → Fin d → ℝ) (hv : IsPolytope v) (w : Real v) (T : (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ)) (hT : IsAffineReflection T)
    (s : Equiv.Perm V) (hs : ∀ a, T (w.1 a) = w.1 (s a)) (hE : ¬ IsExchange v s) :
    s ∈ combAut v ∧ ∃ F : FixedShapes v s × ℝ → Cls v, Topology.IsClosedEmbedding F ∧ (∀ c, F (c, 0) = c.1) ∧
      ∀ c t (x x' : Real v), cl x = F (c, t) → IsRenamed s x x' → cl x' = F (c, -t) := by
  have wp : IsPolytope w.1 := w.2.1
  have inj : Function.Injective w.1 := wp.2.injective
  obtain ⟨b, a, n, h1, h2⟩ := affRefl_of hT
  let f : Dual ℝ (Eh d) := b • LinearMap.fst ℝ ℝ (Fin d → ℝ) + (∑ k, a k • LinearMap.proj k) ∘ₗ LinearMap.snd ℝ ℝ (Fin d → ℝ)
  have fv : ∀ c x, f (c, x) = b * c + ∑ k, a k * x k := fun c x => by
    show b * c + (∑ k, a k • (LinearMap.proj k : (Fin d → ℝ) →ₗ[ℝ] ℝ)) x = _
    simp
  have hR : IsRefl T f := (reflection_iff _ _).2 ⟨n, by rw [fv, h1]; ring, fun x => by rw [h2, fv, mul_one]⟩
  obtain ⟨σ, m, M, sT⟩ := mirror_of_map wp hR fun i => ⟨_, hs i⟩
  obtain rfl : σ = s := Equiv.ext fun a => inj ((sT a).trans (hs a))
  have fw : ∀ Z, IsFace v Z ↔ IsFace w.1 Z := fun Z => by have := w.2.2 Z; simpa using this
  have ff := PT4.Syd.comb_facet fw
  have im : ∀ Z : Set V, σ '' Z = σ ⁻¹' Z := fun Z => Set.ext fun i => ⟨by rintro ⟨j, hj, rfl⟩; show σ (σ j) ∈ Z; rwa [M.invol wp], fun h => ⟨_, h, M.invol wp i⟩⟩
  have sA : σ ∈ combAut v := PT4.Cor.aut_of_proj (PT4.Syd.proj_aff wp T σ fun a => (sT a).symm)
  have hs' : IsCombIso v v σ := sA
  have hN : PT4.Fl.NoExc w.1 f := by
    by_contra hN
    have E := ends_of w M (one_or_facet w M hv hN)
    simp only [← ff, ← im] at E
    exact hE E
  obtain ⟨F, F1, F2, F3⟩ := PT4.Fl.nTop V d v σ hs' w f m hv M hN
  let e : FixedShapes v σ ≃ₜ PT4.Fl.Fix hs' := Homeomorph.setCongr (fixedShapes_eq hs' (M.invol wp))
  refine ⟨sA, fun p => F (e p.1, p.2), F1.comp (e.prodCongr (Homeomorph.refl ℝ)).isClosedEmbedding, fun c => F2 (e c), fun c t x x' hx hr => ?_⟩
  have hx : cl x = F (e c, t) := hx
  show cl x' = F (e c, -t)
  rw [← F3, ← hx, PT4.Fl.act_cl]
  refine congrArg cl (Subtype.ext (funext fun i => ?_))
  have := hr (σ i); rw [M.invol wp] at this; exact this

/-- **Reversed lines through all fixed shapes.** Words: "Let `P` be a `d`-polytope, `d ≥ 1`, and let `s ∈ Aut(P)` be the automorphism by which an affine reflection permutes the vertices of some realization of `P`. Suppose that neither (i) nor (ii) of Theorem 8.1 holds for `s`. Let `M(P)^s` be the set of the classes that `s` fixes.
There is a homeomorphism `F` from `M(P)^s × ℝ` onto a closed subset of `M(P)` with `F(c,0) = c` and `s F(c,t) = F(c,-t)` for all `c ∈ M(P)^s` and `t ∈ ℝ`."
Hand proof: see the header.
Fidelity: `w` is the realization and `T` the reflection. `x` and `x'` are realizations with `[x] = F(c,t)` and `x' = s x`; the conclusion is `[x'] = F(c,-t)`. That `s` is an automorphism is a part of the conclusion and not a hypothesis. -/
theorem reversed_lines_fixed (d : ℕ) (V : Type) [Finite V] (v : V → Fin d → ℝ) (hv : Challenge.IsPolytope v) (w : Realization v) (T : (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ)) (hT : IsAffineReflection T)
    (s : Equiv.Perm V) (hs : ∀ a, T (w.1 a) = w.1 (s a)) (hE : ¬ IsExchange v s) :
    s ∈ Aut v ∧ ∃ F : FixedShapes v s × ℝ → ShapeSpace v, Topology.IsClosedEmbedding F ∧ (∀ c, F (c, 0) = c.1) ∧
      ∀ c t (x x' : Realization v), cls x = F (c, t) → IsRenamed s x x' → cls x' = F (c, -t) :=
  fixed_core d V v hv w T hT s hs hE

end NamelessShapes.Reflections
