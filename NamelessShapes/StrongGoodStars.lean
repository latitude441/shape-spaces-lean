/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.LargeLayoutHosts

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
1. `serves_near`. Let ε serve for σ = (h0; p0). Let σ' be a star whose coefficients differ from those of σ by less than ε/2, and let a regular family of stars differ from σ' by less than ε/2. By the triangle inequality the family differs from σ by less than ε, so it has the hosts that belong to σ. So ε/2 serves for σ'.
2. `step_4_a_strong`. The first claim is 1. The second claim is the second half of Proposition A.2 (ii) of the companion paper (`MarkedFacets.LargeLayouts.proposition_A_2_ii`): carry a family near the image back by the rational bijection and the rational factors, take the hosts there, and carry them forward. The table of the vertices and facets does not change, and (L1) to (L8) speak of this table only.
3. `good_stars_strong`. A star with hosts of every large size is good, because for a number N one takes hosts for the integer max(N, N_0), which have more than N vertices. The host theorem in the strong sense is Proposition A.2 (i). The statement on near stars and images is 2 with δ = ε/2.

=== FIDELITY
Printed (Section 2.4, last paragraph): "Such a star is also good in the first sense, because its hosts have more than N_* vertices for every large integer N_*. By [MF, Proposition A.2(i)] the host theorem above holds in this sense. All stars near a good star are good, and so is the image of a good star under a rational linear bijection of E, also after its forms p_i are multiplied by positive rational numbers [MF, Proposition A.2(ii)]. It remains to check that the arguments of [MF, Steps 4.a and 4.e] apply with this stronger notion of a good star. Step 4.a says that stars near a good star are good, and that rational linear bijections of E and rational positive factors take good stars to good stars. The two statements above, on stars near a good star and on images, take its place. Step 4.e finds vectors of the cuts for which the limiting stars at all vertices are good. Its proof uses only the host theorem, with functions c_i that are not constant, Step 4.a and an intersection of finitely many open dense sets. Hence the other results of [MF] on good stars that we use hold in this sense too."
Printed (companion paper, Step 4.a): "If sigma is good with the number epsilon, each star whose coefficients differ by less than epsilon/2 from those of sigma is good. A linear bijection of E with rational matrix, and rational positive factors at the single forms, take good stars to good stars."
Lean: `Serves r ε h0 p0` is the property of the number ε in the definition of "hosts of every large size" (Appendix A of the companion paper), and `large_iff` says that the library definition `HasHostsOfEveryLargeSize` is "a star, and some ε > 0 serves". `step_4_a_strong` is Step 4.a with "hosts of every large size" in the place of "good", with the number ε/2. The dimension is d = r + 4, forms and vectors have d + 1 coordinates, the image of a form g under L is the form g' with g'(L y) = g(y), and the factors β_i belong to the forms p_i; for the image h' of h there is no factor, as in the print of this paper ("its forms p_i").
`good_stars_strong` has the sentences of the paragraph in their order: good in the first sense, the host theorem, near stars and images. Step 4.e in the strong sense, the other result that the paragraph names, is `NamelessShapes.LargeLayoutHosts.good_vectors_large` and `good_lists_large`.
"Near" in "all stars near a good star" is: for some δ > 0, all stars with coefficients at a distance less than δ. The new list has the same names of the forms p_i.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER, WEAKER and DIFFERENT are the result of a comparison of that reading with the printed sentence.
* `good_stars_strong` WEAKER than the whole paragraph: each of its three parts is the same as its printed sentence (such a star is good in the first sense; the host theorem; the stars near such a star and the images). Missing here: Step 4.e of the companion paper in this sense, which is `good_vectors_large` in the file `LargeLayoutHosts`.
* `step_4_a_strong` WEAKER than the whole paragraph: the same as the one sentence on near stars and images (Step 4.a in this sense), with the number epsilon/2 of the companion paper. Missing: the other sentences, which are in `good_stars_strong`, and Step 4.e.
-/

section
open Module Matrix Filter Topology

namespace NamelessShapes.StrongGoodStars
open MarkedFacets.LargeLayouts
open MarkedFacets.LargeLayouts.Notions (IsBasic)
open PT4.Dm (EV)

/-- The number `ε` serves for the star `(h0; p0)` in the sense of Appendix A of the companion paper: each regular family of stars with coefficients that differ from those of `(h0; p0)` by less than `ε` has, with numbers `f ≥ 1`, `k` and `N0`, for every `N ≥ N0` hosts with more than `N` vertices and with a large layout with the numbers `(N, k, f)`. -/
def Serves (r : ℕ) {I : Type} (ε : ℝ) (h0 : Fin (r + 3 + 2) → ℝ) (p0 : I → Fin (r + 3 + 2) → ℝ) : Prop :=
  ∀ (ν : Type) [Fintype ν] (S : Set (ν → ℝ)), IsBasic S → S.Nonempty → ∀ (h : S → Fin (r + 3 + 2) → ℝ) (p : S → I → Fin (r + 3 + 2) → ℝ),
    IsNearFamily (r + 3) ε h0 p0 h p → ∃ f k N0 : ℕ, 1 ≤ f ∧ ∀ N, N0 ≤ N → ∃ (U K : Type) (_ : Fintype U) (_ : Fintype K) (x : S → U → Fin (r + 4 + 1) → ℝ) (q : S → K → Fin (r + 4 + 1) → ℝ) (Z : Option I ⊕ K → U → Prop),
      IsHostFamily (r + 4) h p x q Z ∧ N < Fintype.card U ∧
      ∃ (a : Fin (N + 101 + f) → U) (b : Fin (N + 101) → U) (s s' : Fin r → U), IsLargeLayout (fun φ => ∃ o, φ = .inl o) Z N k f a b s s'

theorem large_iff {r : ℕ} {I : Type} {h0 : Fin (r + 3 + 2) → ℝ} {p0 : I → Fin (r + 3 + 2) → ℝ} :
    HasHostsOfEveryLargeSize r h0 p0 ↔ IsStar (r + 3) (form h0) (fun i => form (p0 i)) ∧ ∃ ε : ℝ, 0 < ε ∧ Serves r ε h0 p0 := Iff.rfl

theorem serves_near {r : ℕ} {I : Type} {ε : ℝ} {h h' : Fin (r + 3 + 2) → ℝ} {p p' : I → Fin (r + 3 + 2) → ℝ} (G : Serves r ε h p) (a : ∀ j, |h' j - h j| < ε / 2) (b : ∀ i j, |p' i j - p i j| < ε / 2) : Serves r (ε / 2) h' p' :=
  fun ν _ S hS hne hy py F => G ν S hS hne hy py (by have := F.near a b; rwa [add_halves] at this)

/-- **Step 4.a of the companion paper for stars with hosts of every large size.** -/
theorem step_4_a_strong {r : ℕ} {I : Type} [Fintype I] {h : Fin (r + 3 + 2) → ℝ} {p : I → Fin (r + 3 + 2) → ℝ} :
    (∀ ε : ℝ, 0 < ε → Serves r ε h p → ∀ h' p', IsStar (r + 3) (form h') (fun i => form (p' i)) → (∀ j, |h' j - h j| < ε / 2) → (∀ i j, |p' i j - p i j| < ε / 2) → HasHostsOfEveryLargeSize r h' p' ∧ Serves r (ε / 2) h' p') ∧
    (HasHostsOfEveryLargeSize r h p → ∀ (L : (Fin (r + 3 + 2) → ℝ) ≃ₗ[ℝ] (Fin (r + 3 + 2) → ℝ)) (β : I → ℚ), (∀ i j, ∃ z : ℚ, L (Pi.single j 1) i = z) → (∀ i, 0 < β i) →
      ∀ h' p', (∀ y, h' ⬝ᵥ L y = h ⬝ᵥ y) → (∀ i y, p' i ⬝ᵥ L y = β i * (p i ⬝ᵥ y)) → HasHostsOfEveryLargeSize r h' p') :=
  ⟨fun ε ε0 G _ _ S' a b => ⟨⟨S', ε / 2, half_pos ε0, serves_near G a b⟩, serves_near G a b⟩, fun G => (proposition_A_2_ii r I h p G).2⟩

/-- **Section 2.4, last paragraph**, for `d = r + 4`: the results on good stars in the strong sense. -/
theorem good_stars_strong (r : ℕ) :
    -- such a star is also good in the first sense
    (∀ (I : Type) (h : Fin (r + 3 + 2) → ℝ) (p : I → Fin (r + 3 + 2) → ℝ), HasHostsOfEveryLargeSize r h p → IsGood r h p) ∧
    -- the host theorem
    (∀ (I : Type) [Fintype I] (h : Fin (r + 3 + 2) → ℝ) (p0 : I → Fin (r + 3 + 2) → ℝ) (c : (I → Fin (r + 3 + 2) → ℝ) → I → ℝ), (∀ᶠ p in 𝓝 p0, ContinuousAt c p) →
      IsStar (r + 3) (form h) (fun i => form (p0 i + c p0 i • h)) → ∀ O ∈ 𝓝 p0, ∃ O' ⊆ O, IsOpen O' ∧ O'.Nonempty ∧ ∀ p ∈ O', HasHostsOfEveryLargeSize r h fun i => p i + c p i • h) ∧
    -- all stars near a good star are good, and so is the image under a rational linear bijection, also with positive rational factors
    (∀ (I : Type) [Fintype I] (h : Fin (r + 3 + 2) → ℝ) (p : I → Fin (r + 3 + 2) → ℝ), HasHostsOfEveryLargeSize r h p →
      (∃ δ : ℝ, 0 < δ ∧ ∀ h' p', IsStar (r + 3) (form h') (fun i => form (p' i)) → (∀ j, |h' j - h j| < δ) → (∀ i j, |p' i j - p i j| < δ) → HasHostsOfEveryLargeSize r h' p') ∧
      ∀ (L : (Fin (r + 3 + 2) → ℝ) ≃ₗ[ℝ] (Fin (r + 3 + 2) → ℝ)) (β : I → ℚ), (∀ i j, ∃ z : ℚ, L (Pi.single j 1) i = z) → (∀ i, 0 < β i) →
        ∀ h' p', (∀ y, h' ⬝ᵥ L y = h ⬝ᵥ y) → (∀ i y, p' i ⬝ᵥ L y = β i * (p i ⬝ᵥ y)) → HasHostsOfEveryLargeSize r h' p') :=
  ⟨fun _ _ _ G => G.good, proposition_A_2_i r, proposition_A_2_ii r⟩

end NamelessShapes.StrongGoodStars
end
