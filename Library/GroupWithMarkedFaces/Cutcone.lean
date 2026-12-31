/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoPolygonsJoint.CutDepth
public import Library.SymmetryExactAnyDim.RigidAssembly
public import Library.KeptPolygonExact.Cutcone

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: a part of the proof of Lemma 3.4. Written from the Lean proof.

The theorems on the cut cone with free leans hold for the cutting forms sum_i A_l(r,i) h_i - e (s + q(l,r)), where q(l,r) is any linear form that is small on the cone. Put q(l,r) = w(l,r) t_l. Then the two lists of forms are equal, by the definitions, for a facet form and for a cutting form (cutG_K). The bound that is needed is the hypothesis on w(l,r) t_l (ParG.toK). So each of the three facts is the one for free leans.

=== STATEMENTS
* farG : Let the products w(l,r) t_l be small on the cone. If the cap form of a corner is <= 0 at a non-zero vector and all forms of this corner are >= 0 there, then all other forms and the cap forms of all other corners are positive there.
* fzG : Let the products w(l,r) t_l be small on the cone. Then each form is >= 0 at each marked vertex, and it is 0 there exactly if the table says so.
* k1G : Let the products w(l,r) t_l be small on the cone. Then each vector of the cut cone is a sum of non-negative multiples of marked vertices and of vectors on the caps.
-/

/-! # Group with marked faces: cutcone

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology

set_option linter.unusedSectionVars false

namespace PT4.Gf

open PT4.Dm PT4.Jc

open PT4.Dm.Prm (raysB moreB)

open PT4.Fdm (TabR)

variable {D : ℕ} {G N L B : Type} {J : G → Type} [Fintype G] [Fintype N] [Fintype L] [Fintype B] [∀ v, Fintype (J v)] {C : CombJ D G N L B J}

variable {μ : Type} [Fintype μ] {δ : ℝ}

variable {H : N → EV (D + 2)} {s : EV (D + 2)} {u : G → EV (D + 2)} {f : B → EV (D + 2)}

/-- one form at an edge: the row r of the table, the depth e, the slope w r along the form t -/
def EcG (T : (Fin 3 ⊕ μ) → Fin D → ℝ) (e : ℝ) (w : (Fin 3 ⊕ μ) → ℝ) (H : Fin D → EV (D + 2)) (S t : EV (D + 2)) (r : Fin 3 ⊕ μ) : EV (D + 2) := ∑ i, T r i • H i - e • (S + w r • t)

theorem EcG_dot (T : (Fin 3 ⊕ μ) → Fin D → ℝ) (e : ℝ) (w : (Fin 3 ⊕ μ) → ℝ) (H : Fin D → EV (D + 2)) (S t : EV (D + 2)) (r : Fin 3 ⊕ μ) (y : EV (D + 2)) :
    EcG T e w H S t r ⬝ᵥ y = ∑ i, T r i * (H i ⬝ᵥ y) - e * (S ⬝ᵥ y + w r * (t ⬝ᵥ y)) := by
  simp only [EcG, sub_dotProduct, sum_dotProduct, smul_dotProduct, add_dotProduct, smul_eq_mul]

/-- all forms of the cut cone; w l r is the slope of the row r at the edge l -/
def cutG (C : CombJ D G N L B J) (T : L → (Fin 3 ⊕ μ) → Fin D → ℝ) (H : N → EV (D + 2)) (s : EV (D + 2)) (th : L → EV (D + 2)) (e : ℝ) (w : L → (Fin 3 ⊕ μ) → ℝ) : N ⊕ L × (Fin 3 ⊕ μ) → EV (D + 2)
  | .inl n => H n
  | .inr (l, r) => EcG (T l) e (w l) (fun i => H (C.tri l i)) s (th l) r

/-- the slopes are small -/
structure ParG (δ : ℝ) (C : CombJ D G N L B J) (H : N → EV (D + 2)) (s : EV (D + 2)) (th : L → EV (D + 2)) (w : L → (Fin 3 ⊕ μ) → ℝ) : Prop where
  kb : ∀ l r {y : EV (D + 2)}, (∀ n, 0 ≤ H n ⬝ᵥ y) → |w l r * (th l ⬝ᵥ y)| ≤ δ * (s ⬝ᵥ y) ∧ w l r * (th l ⬝ᵥ y) ≤ s ⬝ᵥ y / 1000

variable {T : L → (Fin 3 ⊕ μ) → Fin D → ℝ} (hT : ∀ l, TabR δ (T l)) {th : L → EV (D + 2)} {e : ℝ} {w : L → (Fin 3 ⊕ μ) → ℝ}

/-- the forms of the cut cone are the forms `PT4.Kg.cutK` with the leans w l r • th l -/
theorem cutG_K (T : L → (Fin 3 ⊕ μ) → Fin D → ℝ) (H : N → EV (D + 2)) (s : EV (D + 2)) (th : L → EV (D + 2)) (e : ℝ) (w : L → (Fin 3 ⊕ μ) → ℝ) :
    cutG C T H s th e w = PT4.Kg.cutK C T H s e fun l r => w l r • th l := by
  funext p; rcases p with n | ⟨l, r⟩ <;> rfl

theorem ParG.toK (P : ParG δ C H s th w) : PT4.Kg.KbK δ H s fun l r => w l r • th l := fun l r y h => by
  rw [smul_dotProduct, smul_eq_mul]; exact P.kb l r h

include hT in
theorem farG (R : RlzJ C H s u f) (P : ParG δ C H s th w) (S : SmJ C H s f e) (v : G) (y : EV (D + 2)) (y0 : y ≠ 0) (hh : capJ C H s e v ⬝ᵥ y ≤ 0)
    (hy : ∀ i, 0 ≤ cutG C T H s th e w (rrJ C v i) ⬝ᵥ y) :
    (∀ p, (∀ i, rrJ C v i ≠ p) → 0 < cutG C T H s th e w p ⬝ᵥ y) ∧ ∀ w, w ≠ v → 0 < capJ C H s e w ⬝ᵥ y := by
  rw [cutG_K] at hy ⊢; exact PT4.Kg.farK hT R P.toK S v y y0 hh hy

include hT in
theorem fzG (R : RlzJ C H s u f) (P : ParG δ C H s th w) (S : SmJ C H s f e) (p : N ⊕ L × (Fin 3 ⊕ μ)) (b : B) :
    0 ≤ cutG C T H s th e w p ⬝ᵥ f b ∧ (cutG C T H s th e w p ⬝ᵥ f b = 0 ↔ zfJ C p b) := by
  rw [cutG_K]; exact PT4.Kg.fzK hT R P.toK S p b

include hT in
theorem k1G (R : RlzJ C H s u f) (P : ParG δ C H s th w) (S : SmJ C H s f e) : ∀ y, (∀ p, 0 ≤ cutG C T H s th e w p ⬝ᵥ y) → (∀ v, 0 ≤ capJ C H s e v ⬝ᵥ y) →
    ∃ (a : B → ℝ) (z : G → EV (D + 2)), (∀ b, 0 ≤ a b) ∧ (∀ v, capJ C H s e v ⬝ᵥ z v = 0 ∧ ∀ i, 0 ≤ cutG C T H s th e w (rrJ C v i) ⬝ᵥ z v) ∧ y = ∑ b, a b • f b + ∑ v, z v := by
  rw [cutG_K]; exact PT4.Kg.k1K hT R P.toK S

end PT4.Gf
