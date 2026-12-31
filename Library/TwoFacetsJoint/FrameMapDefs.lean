/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoFacetsJoint.StepLists
public import Library.TwoPolygonsJointAll.FrameChoice

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Two marked facets and the frame map into GL_3, the statements.

The file has definitions, three lemmas and two tests. `csF_eq`, `csG_eq`: a function on S (on [0,1] x S) that is continuous has a semialgebraic graph if and only if it is the restriction of a definable function; one direction takes the graph for the definition, the other substitutes. `nullFrG_N`: a continuous homotopy with semialgebraic graphs is a continuous homotopy. `test_sign`: along [0,1] the determinant of H(t, y) has no zero, so it has the sign of det K; for diag(y,1,1) on y not 0 both signs occur. `test_shear`: the homotopy is M(ty).

Notes on the statements. The text takes any choice of the forms and flags; all choices of the forms are convex. Here ONE choice of the forms and corners is asked for; the text is the same by Step 2 of its Section 3. A corner (a; b, c, d) is a flag with one more edge: three edges at a vertex; the edges (a,b), (a,c) lie in one face, (a,b), (a,d) in another.

=== STATEMENTS
* CsF, CsG, NullG, NFr, NullFrG, NullFrN, FacetIfS, FacetNull, FacetIffS, FacetIffC : Two marked facets and the frame map into GL_3, the statements. DEFINITIONS: `CsF S`, `CsG S`: the continuous functions on S, on [0,1] x S, with a semialgebraic graph over the real algebraic numbers. `NullG G M`: M : S -> GL_3(R) is joined to ONE constant matrix by a homotopy in GL_3(R) with entries in G. `NFr F G`: there are forms l1, l2 (the two hyperplanes) and a corner in each body, all in the class F, such that the frame map M between the two frames of the common plane has `NullG G M`.
* nullFrG_N : The semialgebraic condition implies the condition of the text
-/

/-! # Two facets joint: frame map defs

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.Jf

export PT4.Jl (Fc)

end PT4.Jf

open Module Matrix Filter Topology PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Jf

open PT4.Dm PT4.Jc PT4.Fp PT4.Jl unitInterval

open PT4Fin (Eh hom)

abbrev M3 : Type := Matrix (Fin 3) (Fin 3) ℝ

/-- continuous functions on S with a semialgebraic graph -/
def CsF {k : Type} (S : Set (k → ℝ)) : Set (S → ℝ) := {f | Continuous f ∧ SAlg (Grf f)}

/-- continuous functions on [0,1] x S with a semialgebraic graph -/
def CsG {k : Type} (S : Set (k → ℝ)) : Set (I × S → ℝ) := {f | Continuous f ∧ SAlg {z : (k ⊕ Unit) ⊕ Unit → ℝ | ∃ (t : I) (y : S), z = Sum.elim (Sum.elim y.1 fun _ => (t : ℝ)) fun _ => f (t, y)}}

/-- M is joined to one constant matrix by a homotopy in GL_3(R) with entries in the class G -/
def NullG {S : Type} (G : Set (I × S → ℝ)) (M : S → M3) : Prop :=
  ∃ (K : M3) (H : I × S → M3), (∀ i j, (fun x => H x i j) ∈ G) ∧ (∀ x, (H x).det ≠ 0) ∧ (∀ y, H (0, y) = K) ∧ ∀ y, H (1, y) = M y

/-- the joint frame map of the family of two facets is null-homotopic, in the classes F, G -/
def NFr {S : Type} (F : Set (S → ℝ)) (G : Set (I × S → ℝ)) {V V' : Type} (L : Set (Set V)) (L' : Set (Set V')) (g : S → V → EV 5) (g' : S → V' → EV 5) : Prop :=
  ∃ (l1 l2 : S → EV 5) (a b c d : V) (A B : Ft L) (a' b' c' d' : V') (A' B' : Ft L') (M : S → M3), (∀ i, (fun y => l1 y i) ∈ F) ∧ (∀ i, (fun y => l2 y i) ∈ F) ∧ (∀ y, Pos2 (g y) (g' y) (l1 y) (l2 y)) ∧
    Cor (fun (f : Ft L) v => v ∈ f.1) a b c d A B ∧ Cor (fun (f : Ft L') v => v ∈ f.1) a' b' c' d' A' B' ∧
    (∀ y j, frm (l2 y) (g' y) a' b' c' d' j = ∑ i, M y i j • frm (l1 y) (g y) a b c d i) ∧ NullG G M

/-- the condition of Theorem 1 with a semialgebraic homotopy -/
def NullFrG {k : Type} {S : Set (k → ℝ)} {V V' : Type} (L : Set (Set V)) (L' : Set (Set V')) (g : S → V → EV 5) (g' : S → V' → EV 5) : Prop := NFr (CsF S) (CsG S) L L' g g'

/-- the condition of Theorem 1 with a continuous homotopy -/
def NullFrN {S : Type} [TopologicalSpace S] {V V' : Type} (L : Set (Set V)) (L' : Set (Set V')) (g : S → V → EV 5) (g' : S → V' → EV 5) : Prop := NFr {f : S → ℝ | Continuous f} {f : I × S → ℝ | Continuous f} L L' g g'

/-- THE HALF "IF", every S -/
def FacetIfS : Prop := ∀ (s : Type) [Fintype s] (E H : Finset (MvPolynomial s ℚ)), (Basic E H).Nonempty →
  ∀ (V V' : Type) [Fintype V] [Fintype V'] (L : Set (Set V)) (L' : Set (Set V')) (g : Basic E H → V → EV 5) (g' : Basic E H → V' → EV 5),
  (∀ v a, Reg E H fun y => g y v a) → (∀ v a, Reg E H fun y => g' y v a) → (∀ y, Fac3 L (g y)) → (∀ y, Fac3 L' (g' y)) → NullFrG L L' g g' → RealizedF E H L L' g g'

/-- the vector of a point of R^4 in R^5 -/
noncomputable def ve (p : Fin 4 → ℝ) : EV 5 := ![1, p 0, p 1, p 2, p 3]

/-- in a regular family of 4-polytopes with one face lattice the frame map of two disjoint facets is null-homotopic -/
def FacetNull : Prop := ∀ (s : Type) [Fintype s] (E H : Finset (MvPolynomial s ℚ)), (Basic E H).Nonempty → ∀ (U : Type) [Fintype U] (Q : Basic E H → U → Fin 4 → ℝ), (∀ u k, Reg E H fun y => Q y u k) →
  (∀ y, PU6.IsPolytope (Q y)) → (∀ y y', PU6.IsCombIso (Q y) (Q y') (Equiv.refl U)) →
  ∀ (V V' : Type) [Fintype V] [Fintype V'] (L : Set (Set V)) (L' : Set (Set V')) (e : V → U) (e' : V' → U), Function.Injective e → Function.Injective e' → (∀ v v', e v ≠ e' v') →
  (∀ y, PT4Fin.IsFacet (Q y) (Set.range e) ∧ PT4Fin.IsFacet (Q y) (Set.range e')) → (∀ y Z, Fc (fun v => ve (Q y (e v))) Z ↔ Z ∈ L) → (∀ y Z, Fc (fun v => ve (Q y (e' v))) Z ↔ Z ∈ L') →
  NullFrG L L' (fun y v => ve (Q y (e v))) fun y v => ve (Q y (e' v))

/-- THEOREM 1, every S -/
def FacetIffS : Prop := ∀ (s : Type) [Fintype s] (E H : Finset (MvPolynomial s ℚ)), (Basic E H).Nonempty →
  ∀ (V V' : Type) [Fintype V] [Fintype V'] (L : Set (Set V)) (L' : Set (Set V')) (g : Basic E H → V → EV 5) (g' : Basic E H → V' → EV 5),
  (∀ v a, Reg E H fun y => g y v a) → (∀ v a, Reg E H fun y => g' y v a) → (∀ y, Fac3 L (g y)) → (∀ y, Fac3 L' (g' y)) → (∀ y, IsSys (g y) (g' y)) → (RealizedF E H L L' g g' ↔ NullFrG L L' g g')

/-- THEOREM 1 for a compact S, with a continuous homotopy -/
def FacetIffC : Prop := ∀ (s : Type) [Fintype s] (E H : Finset (MvPolynomial s ℚ)), (Basic E H).Nonempty → IsCompact (Basic E H) →
  ∀ (V V' : Type) [Fintype V] [Fintype V'] (L : Set (Set V)) (L' : Set (Set V')) (g : Basic E H → V → EV 5) (g' : Basic E H → V' → EV 5),
  (∀ v a, Reg E H fun y => g y v a) → (∀ v a, Reg E H fun y => g' y v a) → (∀ y, Fac3 L (g y)) → (∀ y, Fac3 L' (g' y)) → (∀ y, IsSys (g y) (g' y)) → (RealizedF E H L L' g g' ↔ NullFrN L L' g g')

variable {k : Type} {S : Set (k → ℝ)}

theorem csF_eq [Finite k] (hS : Dn fun y => y ∈ S) : CsF S = CD S := Set.ext fun f => and_congr_right fun _ => ⟨grf_df, fun ⟨_, a, b⟩ => grf_to hS a b⟩

theorem csG_eq [Finite k] (hS : Dn fun y => y ∈ S) : CsG S = CDT S := Set.ext fun f => and_congr_right fun _ => by
  let φ : ℝ → S → ℝ := fun t y => f (Set.projIcc 0 1 zero_le_one t, y)
  have e : {z : (k ⊕ Unit) ⊕ Unit → ℝ | ∃ (t : I) (y : S), z = Sum.elim (Sum.elim y.1 fun _ => (t : ℝ)) fun _ => f (t, y)} = GrfT φ := by
    ext z; constructor
    · rintro ⟨t, y, h⟩; exact ⟨y, t, t.2, by rw [h]; simp only [φ, Set.projIcc_val]⟩
    · rintro ⟨y, t, ht, h⟩; exact ⟨⟨t, ht⟩, y, by rw [h]; simp only [φ, Set.projIcc_of_mem zero_le_one ht]⟩
  rw [e]
  constructor
  · intro h; obtain ⟨f', a, b⟩ := grfT_df h
    exact ⟨f', a, fun x => by rw [b _ x.1.2]; simp only [φ, Set.projIcc_val]⟩
  · rintro ⟨f', a, b⟩
    exact grfT_to hS a fun t ht y => by simp only [φ, Set.projIcc_of_mem zero_le_one ht]; exact b (⟨t, ht⟩, y)

theorem NFr.mono {S : Type} {F F' : Set (S → ℝ)} {G G' : Set (I × S → ℝ)} (hF : F ⊆ F') (hG : G ⊆ G') {V V' : Type} {L : Set (Set V)} {L' : Set (Set V')} {g : S → V → EV 5} {g' : S → V' → EV 5} (h : NFr F G L L' g g') : NFr F' G' L L' g g' := by
  obtain ⟨l1, l2, a, b, c, d, A, B, a', b', c', d', A', B', M, h1, h2, h3, h4, h5, h6, K, H, h7, h8⟩ := h
  exact ⟨l1, l2, a, b, c, d, A, B, a', b', c', d', A', B', M, fun i => hF (h1 i), fun i => hF (h2 i), h3, h4, h5, h6, K, H, fun i j => hG (h7 i j), h8⟩

/-- the semialgebraic condition implies the condition of the text -/
theorem nullFrG_N {V V' : Type} {L : Set (Set V)} {L' : Set (Set V')} {g : S → V → EV 5} {g' : S → V' → EV 5} (h : NullFrG L L' g g') : NullFrN L L' g g' := NFr.mono (F := CsF S) (G := CsG S) (fun _ q => q.1) (fun _ q => q.1) h

end PT4.Jf
