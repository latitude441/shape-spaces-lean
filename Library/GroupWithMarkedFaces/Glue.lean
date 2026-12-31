/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.GroupWithMarkedFaces.Cutcone
public import Library.TwoPolygonsJoint.GlueTheorem
public import Library.KeptPolygonExact.GroupGlue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: a part of the proofs of Lemmas 3.6 and 3.7. Written from the Lean proof.

GeoG.toK. The properties for one point, the frame condition and the fact that neighbours are different corners give the data of the glueing theorem with marked vertices. So the table, the polytope, "each realization belongs to one point" and "two points give polytopes that are not equivalent" follow from that theorem.
glue_endG. Write the vectors as points of R^d with a positive factor. The table does not depend on the point of S, so all lists have the same faces. For a realization each glued form gives a form with the same zeros, so the realization has the table. This gives a point y and a linear bijection with positive factors, that is a projective equivalence. The point is unique.

=== STATEMENTS
* glue_endG : Let the data of the glueing be given for all points of S and let each host be rigid. Then the glued lists are polytopes with one list of faces, each realization with these faces is projectively equivalent, with names, to the polytope of exactly one point of S, and the zero set of each glued form is a face.
-/

/-! # Group with marked faces: glue

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix

set_option linter.unusedSectionVars false

namespace PT4.Gf

open PT4.Dm PT4.Jc

open PT4Fin PT4.Sm2

open PT4.Du (Dc Eqv Cht)

/-- the data for the glue; at an edge there are two cases: one state and one frame, or a vertex of the host at one end goes to the ray of a vertex of the host at the other end -/
structure GeoG {m : ℕ} {K P G B : Type} {I : G → Type} {U : G → Type} [Fintype P] [Fintype G] [Fintype B] [∀ v, Fintype (I v)] (A : K → P → EV m) (h : K → G → EV m) (f : K → B → EV m) (r : ∀ v, I v → P) (Zf : P → B → Prop) (adj : G → G → Prop) (x : ∀ v, K → U v → EV m) : Prop where
  ln : ∀ j, ∃ l : EV m, ∀ y, y ≠ 0 → (∀ p, 0 ≤ A j p ⬝ᵥ y) → 0 < l ⬝ᵥ y
  k1 : ∀ j y, (∀ p, 0 ≤ A j p ⬝ᵥ y) → (∀ v, 0 ≤ h j v ⬝ᵥ y) →
    ∃ (c : B → ℝ) (z : G → EV m), (∀ b, 0 ≤ c b) ∧ (∀ v, h j v ⬝ᵥ z v = 0 ∧ ∀ i, 0 ≤ A j (r v i) ⬝ᵥ z v) ∧ y = ∑ b, c b • f j b + ∑ v, z v
  far : ∀ j v y, y ≠ 0 → h j v ⬝ᵥ y ≤ 0 → (∀ i, 0 ≤ A j (r v i) ⬝ᵥ y) → (∀ p, (∀ i, r v i ≠ p) → 0 < A j p ⬝ᵥ y) ∧ ∀ v', v' ≠ v → 0 < h j v' ⬝ᵥ y
  fn : ∀ j p b, 0 ≤ A j p ⬝ᵥ f j b ∧ (A j p ⬝ᵥ f j b = 0 ↔ Zf p b)
  fh : ∀ j v b, 0 < h j v ⬝ᵥ f j b
  f0 : ∀ b, ∃ v i, ¬ Zf (r v i) b
  fk : ∀ j b y, (∀ v i, Zf (r v i) b → A j (r v i) ⬝ᵥ y = 0) → ∃ c : ℝ, y = c • f j b
  fi : ∀ b b', (∀ p, Zf p b → Zf p b') → b' = b
  k0 : ∀ j p, (∀ v i, r v i ≠ p) → ∀ y, (∀ b, Zf p b → y ⬝ᵥ f j b = 0) → ∃ c : ℝ, y = c • A j p
  jn : ∀ j p p' (c : ℝ), (∀ v i, r v i ≠ p) → (∀ v i, r v i ≠ p') → A j p' = c • A j p → p' = p
  frame : ∀ v v', adj v v' → ∀ j j' (Θ : EV m ≃ₗ[ℝ] EV m), (∀ i i', r v i = r v' i' → ∃ c : ℝ, 0 < c ∧ ∀ y, A j' (r v i) ⬝ᵥ Θ y = c * (A j (r v i) ⬝ᵥ y)) →
    (j = j' ∧ ∃ c : ℝ, 0 < c ∧ ∀ y, Θ y = c • y) ∨ ∃ (u : U v) (u' : U v') (c : ℝ), Θ (x v j u) = c • x v' j' u'
  frd : ∀ v v', adj v v' → ∀ j (Θ : EV m ≃ₗ[ℝ] EV m), (∀ i i', r v i = r v' i' → ∃ c : ℝ, 0 < c ∧ ∀ y, A j (r v i) ⬝ᵥ Θ y = c * (A j (r v i) ⬝ᵥ y)) → ∃ c : ℝ, 0 < c ∧ ∀ y, Θ y = c • y
  con : ∀ v v', Relation.ReflTransGen adj v v'
  edge : ∃ v v', adj v v'
  irr : ∀ v v', adj v v' → v ≠ v'

section

variable {D : ℕ} {K : Type} {P G B : Type} {I : G → Type} [Fintype P] [Fintype G] [Fintype B] [∀ v, Fintype (I v)]

variable {U S : G → Type} [∀ v, Fintype (U v)] [∀ v, Fintype (S v)]

variable {A : K → P → (EV (D + 2))} {h : K → G → (EV (D + 2))} {f : K → B → (EV (D + 2))} {r : ∀ v, I v → P} {Zf : P → B → Prop} {adj : G → G → Prop}
  {x : ∀ v, K → U v → (EV (D + 2))} {s : ∀ v, K → S v → (EV (D + 2))} {Z : ∀ v, Option (I v) ⊕ S v → U v → Prop}

/-- one state: the data -/
theorem GeoG.one (GG : GeoG A h f r Zf adj x) (j : K) : GeoJ (fun _ : Unit => A j) (fun _ => h j) (fun _ => f j) r Zf adj where
  ln _ := GG.ln j
  k1 _ := GG.k1 j
  far _ := GG.far j
  fn _ := GG.fn j
  fh _ := GG.fh j
  f0 := GG.f0
  fk _ := GG.fk j
  fi := GG.fi
  k0 _ := GG.k0 j
  jn _ := GG.jn j
  frame := fun v v' e _ _ Θ H => ⟨rfl, GG.frd v v' e j Θ H⟩
  con := GG.con
  edge := GG.edge

/-- these data are data of the record `PT4.Kg.GeoK` (marked vertices, two cases at an edge) -/
theorem GeoG.toK (GG : GeoG A h f r Zf adj x) : PT4.Kg.GeoK A h f r Zf adj x := ⟨GG.one, GG.frame, GG.irr⟩

variable (HH : HstJ A h r x s Z) (GG : GeoG A h f r Zf adj x)

include HH GG

omit HH GG in
/-- the lock of all hosts -/
def LkG (Z' : ∀ v, Option (I v) ⊕ S v → U v → Prop) (x : ∀ v, K → U v → EV (D + 2)) : Prop := ∀ v (y : U v → EV (D + 2)) (t : S v → EV (D + 2)), (∀ σ u, 0 ≤ t σ ⬝ᵥ y u ∧ (t σ ⬝ᵥ y u = 0 ↔ Z' v (.inr σ) u)) →
    ∃ (j : K) (Ψ : EV (D + 2) ≃ₗ[ℝ] EV (D + 2)) (c : U v → ℝ), ∀ u, 0 < c u ∧ y u = c u • Ψ (x v j u)

/-- THE END FORM: polytopes w j with one lattice; each realization of the lattice is equivalent to exactly one w j -/
theorem glue_endG [Nonempty K] (LK : LkG Z x) (T : Eh (D + 1) ≃ₗ[ℝ] EV (D + 2)) (w : K → (B ⊕ (Σ v, U v)) → Fin (D + 1) → ℝ) (c : K → (B ⊕ (Σ v, U v)) → ℝ) (hT : ∀ j V, 0 < c j V ∧ T (hom (w j) V) = c j V • XV f x j V) :
    (∀ j, PU6.IsPolytope (w j)) ∧ (∀ j j', PU6.IsCombIso (w j) (w j') (Equiv.refl _)) ∧ (∀ j (W : (B ⊕ (Σ v, U v)) → Fin (D + 1) → ℝ), PU6.IsCombIso (w j) W (Equiv.refl _) → ∃! j', PU6.IsProjIso (w j') W (Equiv.refl _)) ∧
      ∀ j F, PU6.IsFace (w j) {V | HF A s j F ⬝ᵥ XV f x j V = 0} := by
  classical
  have p := fun j => (PT4.Kg.glue_polK HH GG.toK j).dc
  have CC : ∀ j, Cht (XV f x j) (w j) := fun j => ⟨T, c j, hT j⟩
  have rf : ∀ {ι : Type} (Z : Set ι), (Equiv.refl ι) '' Z = Z := fun Z => by simp
  have fs : ∀ j j' Z, PU6.IsFace (w j) Z → PU6.IsFace (w j') Z := fun j j' Z q => ((CC j').face Z).2
    ((p j).same (p j') (fun g V => (PT4.Kg.HF_tabK HH GG.toK j' g V).trans (PT4.Kg.HF_tabK HH GG.toK j g V).symm) Z (((CC j).face Z).1 q))
  have br : ∀ j (W : (B ⊕ (Σ v, U v)) → Fin (D + 1) → ℝ), PU6.IsProjIso (w j) W (Equiv.refl _) ↔ Eqv (XV f x j) (fun V => T (hom W V)) := fun j W =>
    (CC j).proj (show Cht (fun V => T (hom W V)) (W ∘ Equiv.refl _) from ⟨T, fun _ => 1, fun V => ⟨one_pos, (one_smul ℝ _).symm⟩⟩)
  have fcs : ∀ j F, PU6.IsFace (w j) {V | HF A s j F ⬝ᵥ XV f x j V = 0} := fun j g => ((CC j).face {V | HF A s j g ⬝ᵥ XV f x j V = 0}).2 ⟨HF A s j g, (p j).nn g, rfl⟩
  refine ⟨fun j => (p j).poly (CC j), fun j j' Z => by rw [rf]; exact ⟨fs j j' Z, fs j' j Z⟩, fun j W hW => ?_, fcs⟩
  have par : ∀ g, ∃ t : EV (D + 2), ∀ V, 0 ≤ t ⬝ᵥ T (hom W V) ∧ (t ⬝ᵥ T (hom W V) = 0 ↔ Tb r Zf Z g V) := by
    intro g
    obtain ⟨φ, h1, h2⟩ := (face_iff W _).1 ((hW _).1 (fcs j g))
    obtain ⟨z, hz⟩ := PT4.Du.rep' T φ
    refine ⟨z, fun V => ⟨by rw [← hz]; exact h1 V, ?_⟩⟩
    rw [← hz, ← PT4.Kg.HF_tabK HH GG.toK j]
    have := Set.ext_iff.1 h2 V
    rw [rf] at this
    exact this.symm
  choose t ht using par
  obtain ⟨j', hj'⟩ := PT4.Kg.realK HH GG.toK LK _ t ht
  refine ⟨j', (br j' W).2 hj', fun j'' e' => ?_⟩
  obtain ⟨g, m, hm⟩ := (br j'' W).1 e'
  obtain ⟨g', m', hm'⟩ := hj'
  refine PT4.Kg.distK HH GG.toK ⟨g.trans g'.symm, fun V => (m' V)⁻¹ * m V, fun V => ⟨mul_pos (inv_pos.2 (hm' V).1) (hm V).1, ?_⟩⟩
  have h1 : g' (XV f x j' V) = (m' V)⁻¹ • T (hom W V) := by rw [show T (hom W V) = _ from (hm' V).2, smul_smul, inv_mul_cancel₀ (hm' V).1.ne', one_smul]
  show XV f x j' V = _ • g'.symm (g (XV f x j'' V))
  rw [← map_smul, LinearEquiv.eq_symm_apply, h1, show T (hom W V) = _ from (hm V).2, smul_smul]

end

end PT4.Gf
