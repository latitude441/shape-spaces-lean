/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.ShortProofs.WeakSystems
public import NamelessShapes.SmallClaims

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Let u = (u_1, ..., u_k) be in {1,-1}^k. Send u to the diagonal matrix diag(u_1, ..., u_k, u_1 u_2 ... u_k) of size k+1. This is a homomorphism into O(k+1). It is injective, because the first k diagonal entries give u back.
The determinant is (u_1 ... u_k)^2 = 1. A reflection has the determinant -1. So no matrix of the image is a reflection.
For n >= k+1 fill the diagonal with n-k-1 further entries 1.

=== FIDELITY
Printed (Section 1.7): "The group {1,-1}^k embeds in O(k+1) without reflections, and this is the reason for the bound d >= k+1."
Lean: `signs_embed`. For each k there is an injective homomorphism of {1,-1}^k into the group of the linear isometries of the Euclidean space R^(k+1), and no element of the image is a reflection in a hyperplane through 0.
`signs_embed_explicit` gives the map and the group O(n) for each n >= k+1. The words after "and this is the reason" are a comment, not a claim.
The last sentences of the paragraph (few weak inequalities) are `Short4.A.complex_system`; they are not repeated here.
Reader verdict (the Lean statements were read without the printed text, and then compared with it): `signs_embed` SAME. `signs_embed_explicit` STRONGER: for each O(n) with n >= k+1, with the diagonal map of the printed proof.
-/

namespace NamelessShapes.Remarks

open NamelessShapes.Challenge

/-- The signs `u₁, …, u_k` go to the diagonal matrix with the entries `u₁, …, u_k, u₁⋯u_k, 1, …, 1` in `O(n)`, `n ≥ k + 1`. This is an injective homomorphism, and no image is a reflection. -/
theorem signs_embed_explicit {k n : ℕ} (h : k + 1 ≤ n) : ∃ f : (Fin k → ℤˣ) →* O n, Function.Injective f ∧ (∀ u, ¬ IsReflection (f u)) ∧
    ∀ u x (i : Fin n), f u x i = (if h : i.1 < k then ((u ⟨i.1, h⟩ : ℤ) : ℝ) else if i.1 = k then ((∏ j, u j : ℤˣ) : ℤ) else 1) * x i := by
  refine ⟨(PT4.Cor.sg n).comp (Short4.A.dg k n), (PT4.Cor.sg_inj n).comp (Short4.A.dg_inj (by omega)), fun u => Short4.A.sg_noref (Short4.A.dg_prod h u), fun u x i => ?_⟩
  show (((Short4.A.dg k n u i : ℤˣ) : ℤ) : ℝ) * x i = _
  congr 1
  show (((if h : i.1 < k then u ⟨i, h⟩ else if i.1 = k then ∏ j, u j else 1 : ℤˣ) : ℤ) : ℝ) = _
  split_ifs <;> simp

/-- **Section 1.7.** The group `{1, -1}^k` embeds in `O(k+1)` without reflections. -/
theorem signs_embed (k : ℕ) : ∃ f : (Fin k → ℤˣ) →* O (k + 1), Function.Injective f ∧ ∀ u, ¬ IsReflection (f u) := by
  obtain ⟨f, h1, h2, -⟩ := signs_embed_explicit (k := k) le_rfl
  exact ⟨f, h1, h2⟩

end NamelessShapes.Remarks
