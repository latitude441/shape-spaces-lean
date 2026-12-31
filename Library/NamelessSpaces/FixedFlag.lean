/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedSym.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # Nameless spaces: fixed flag

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PL.N2.Flag

open PU6 (IsPolytope IsFace IsCombIso)

open PT4.GConv (Vf rk vf_univ face_rk_lt isFace_vf vf_empty rk_univ)

open PT4.Mk (Cov aut_iff vertex_vf fix_face)

open PT4Fin (hom)

/-- A complete flag of the `d`-polytope `v`: faces `F 0 ⊂ F 1 ⊂ ... ⊂ F (d-1)`, none of them empty and none of them the whole polytope.
(`d` such faces in a strict chain have the dimensions `0, ..., d-1`: `flag_dim` below.) -/
structure CompleteFlag {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (F : Fin d → Set V) : Prop where
  face : ∀ i, IsFace v (F i)
  chain : StrictMono F
  nonempty : ∀ i, (F i).Nonempty
  proper : ∀ i, F i ≠ Set.univ

theorem flag_rk {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ} (hv : IsPolytope v) {F : Fin d → Set V} (hF : CompleteFlag v F) (i : Fin d) :
    rk (hom v) (F i) = i.1 + 1 := by
  have lo : ∀ (n : ℕ) (h : n < d), n + 1 ≤ rk (hom v) (F ⟨n, h⟩) := by
    intro n
    induction n with
    | zero =>
      intro h
      have := face_rk_lt (vf_empty v) (Set.empty_ssubset.2 (hF.nonempty ⟨0, h⟩))
      omega
    | succ n ih =>
      intro h
      have h1 := ih (by omega)
      have := face_rk_lt ((isFace_vf v _).1 (hF.face ⟨n, by omega⟩)) (hF.chain (show (⟨n, by omega⟩ : Fin d) < ⟨n + 1, h⟩ from Nat.lt_succ_self n))
      omega
  have hi : ∀ (k n : ℕ) (h : n < d), n + 1 + k = d → rk (hom v) (F ⟨n, h⟩) ≤ n + 1 := by
    intro k
    induction k with
    | zero =>
      intro n h e
      have := face_rk_lt ((isFace_vf v _).1 (hF.face ⟨n, h⟩)) (Set.ssubset_univ_iff.2 (hF.proper ⟨n, h⟩))
      rw [rk_univ hv] at this
      omega
    | succ k ih =>
      intro n h e
      have h1 := ih (n + 1) (by omega) (by omega)
      have := face_rk_lt ((isFace_vf v _).1 (hF.face ⟨n, h⟩)) (hF.chain (show (⟨n, h⟩ : Fin d) < ⟨n + 1, by omega⟩ from Nat.lt_succ_self n))
      omega
  have h1 := lo i.1 i.2
  have h2 := hi (d - (i.1 + 1)) i.1 i.2 (by omega)
  exact le_antisymm h2 h1

/-- SOURCE: "An automorphism of a polytope that keeps each
face of one complete flag is the identity."
HAND PROOF. Let `F 0 ⊂ ... ⊂ F (d-1)` be the flag and `F d` the whole polytope. The dimensions of these faces are `0, ..., d`. We show by induction that
the automorphism `σ` fixes each vertex of `F i`. `F 0` is one vertex and `σ` keeps it. Let `σ` fix each vertex of `R = F i`, and let `K = F (i+1)`,
which `σ` keeps; `R` is a facet of `K`. Each facet `H` of `K` that has a common facet `R ∩ R'` with a facet `R'` that is fixed pointwise is kept,
because `R'` and `H` are the only facets of `K` that contain it; by induction on the dimension `σ` fixes the vertices of `H`. The facets
of `K` are connected by such steps, and each vertex of `K` lies in a facet, so `σ` fixes all vertices of `K` (this step is the theorem
`PT4.Mk.fix_face`). For `i = d - 1` all vertices are fixed.
FIDELITY. A `d`-polytope is the finite list `v` of its vertices (`IsPolytope`: convex position, affine span `ℝ^d`), a face is the set of the names at which a
non-negative affine function is zero, an automorphism is a permutation `σ` of the names that carries faces to faces in both directions (`IsCombIso v v σ`), as in Section 2.1 of
the paper. "Keeps each face of the flag" is `σ '' F i = F i`. The flag has the `d` proper non-empty faces; the empty face and the
whole polytope are kept by every automorphism. All `d ≥ 0` are covered. No difference to the printed statement; the printed proof
uses that the flags are connected, this one uses the propagation from a face to a face. -/
theorem automorphism_fixing_flag {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ} (hv : IsPolytope v) {F : Fin d → Set V} (hF : CompleteFlag v F)
    {σ : Equiv.Perm V} (hσ : IsCombIso v v σ) (hk : ∀ i, σ '' F i = F i) : σ = 1 := by
  have A := (aut_iff v σ).1 hσ
  have key : ∀ (n : ℕ) (h : n < d), ∀ a ∈ F ⟨n, h⟩, σ a = a := by
    intro n
    induction n with
    | zero =>
      intro h
      refine fix_face (vf_empty v) (vertex_vf hv) A _ _ ∅ rfl ((isFace_vf v _).1 (hF.face _)) (hk _) ⟨vf_empty v, Set.empty_ssubset.2 (hF.nonempty _), ?_⟩ (fun i hi => hi.elim)
      rw [flag_rk hv hF, PT4.GConv.rk_empty]
    | succ n ih =>
      intro h
      refine fix_face (vf_empty v) (vertex_vf hv) A _ _ (F ⟨n, by omega⟩) rfl ((isFace_vf v _).1 (hF.face _)) (hk _)
        ⟨(isFace_vf v _).1 (hF.face _), hF.chain (show (⟨n, by omega⟩ : Fin d) < ⟨n + 1, h⟩ from Nat.lt_succ_self n), ?_⟩ (ih (by omega))
      rw [flag_rk hv hF, flag_rk hv hF]
  have su : σ '' Set.univ = Set.univ := Set.image_univ_of_surjective σ.surjective
  refine Equiv.ext fun a => ?_
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine fix_face (vf_empty v) (vertex_vf hv) A _ Set.univ ∅ rfl (vf_univ _) su ⟨vf_empty v, Set.empty_ssubset.2 ⟨a, trivial⟩, ?_⟩ (fun i hi => hi.elim) a trivial
    rw [rk_univ hv, PT4.GConv.rk_empty]
  · refine fix_face (vf_empty v) (vertex_vf hv) A _ Set.univ (F ⟨d - 1, by omega⟩) rfl (vf_univ _) su
      ⟨(isFace_vf v _).1 (hF.face _), Set.ssubset_univ_iff.2 (hF.proper _), ?_⟩ (key _ _) a trivial
    rw [rk_univ hv, flag_rk hv hF]
    show d - 1 + 1 + 1 = d + 1
    omega

end PL.N2.Flag
