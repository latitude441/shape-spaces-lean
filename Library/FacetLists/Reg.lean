/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.BasicSys.Any

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
REGULAR FUNCTIONS ON A BASIC SET, AND THEIR GRAPH. `Reg E H f`: f : Basic E H -> R is a quotient of two polynomials over Q, and the denominator has no zero on the basic set. Sums, products, quotients (without zeros of the denominator) of regular functions are regular. `graph`: for finitely many regular functions f j the set of the points (y, f y) is a basic set again, and y -> (y, f y) is a bijection.
(y,z) is in the graph if and only if y is in the basic set and q_j(y) z_j - p_j(y) = 0 for each j, because q_j(y) is not 0.

Notes on the statements. All coefficients are rational. No topology is stated here.

=== STATEMENTS
* Reg, graph : A function on a basic set over Q is regular if it is one quotient of two polynomials over Q with a denominator that has no zero on the set (`Reg`). Sums, products and quotients of regular functions are regular. For finitely many regular functions f_j the set of the points (y, f(y)) is a basic set over Q again, and y -> (y, f(y)) is a bijection (`graph`).
* mem : a regular function has its values in each field that contains the point
-/

/-! # Facet lists: reg

An extract: this file holds only a part of the declarations of a larger file. -/

open PT4.Ari

namespace PT4.Fp

variable {s : Type} {E H : Finset (MvPolynomial s ℚ)}

def Reg (E H : Finset (MvPolynomial s ℚ)) (f : Basic E H → ℝ) : Prop := ∃ p q : MvPolynomial s ℚ, ∀ y, ev y.1 q ≠ 0 ∧ f y = ev y.1 p / ev y.1 q

theorem Reg.poly (p : MvPolynomial s ℚ) : Reg E H fun y => ev y.1 p := ⟨p, 1, fun y => by simp [ev]⟩

theorem Reg.coord (i : s) : Reg E H fun y => y.1 i := ⟨MvPolynomial.X i, 1, fun y => by simp [ev]⟩

theorem Reg.const (c : ℚ) : Reg E H fun _ => (c : ℝ) := ⟨MvPolynomial.C c, 1, fun y => by simp [ev]⟩

theorem Reg.add {f g : Basic E H → ℝ} (hf : Reg E H f) (hg : Reg E H g) : Reg E H fun y => f y + g y := by
  obtain ⟨p, q, h⟩ := hf; obtain ⟨p', q', h'⟩ := hg
  refine ⟨p * q' + q * p', q * q', fun y => ?_⟩
  have a := (h y).1; have b := (h' y).1
  have e1 : ev y.1 (q * q') = ev y.1 q * ev y.1 q' := by simp [ev]
  have e2 : ev y.1 (p * q' + q * p') = ev y.1 p * ev y.1 q' + ev y.1 q * ev y.1 p' := by simp [ev]
  rw [e1, e2]
  exact ⟨mul_ne_zero a b, by beta_reduce; rw [(h y).2, (h' y).2, div_add_div _ _ a b]⟩

theorem Reg.mul {f g : Basic E H → ℝ} (hf : Reg E H f) (hg : Reg E H g) : Reg E H fun y => f y * g y := by
  obtain ⟨p, q, h⟩ := hf; obtain ⟨p', q', h'⟩ := hg
  refine ⟨p * p', q * q', fun y => ?_⟩
  have e1 : ev y.1 (q * q') = ev y.1 q * ev y.1 q' := by simp [ev]
  have e2 : ev y.1 (p * p') = ev y.1 p * ev y.1 p' := by simp [ev]
  rw [e1, e2]
  exact ⟨mul_ne_zero (h y).1 (h' y).1, by beta_reduce; rw [(h y).2, (h' y).2, div_mul_div_comm]⟩

theorem Reg.neg {f : Basic E H → ℝ} (hf : Reg E H f) : Reg E H fun y => -f y := by
  obtain ⟨p, q, h⟩ := hf
  refine ⟨-p, q, fun y => ⟨(h y).1, ?_⟩⟩
  have e : ev y.1 (-p) = -ev y.1 p := by simp [ev]
  beta_reduce; rw [e, (h y).2, neg_div]

theorem Reg.sub {f g : Basic E H → ℝ} (hf : Reg E H f) (hg : Reg E H g) : Reg E H fun y => f y - g y := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem Reg.div {f g : Basic E H → ℝ} (hf : Reg E H f) (hg : Reg E H g) (h0 : ∀ y, g y ≠ 0) : Reg E H fun y => f y / g y := by
  obtain ⟨p, q, h⟩ := hf; obtain ⟨p', q', h'⟩ := hg
  have a' : ∀ y : Basic E H, ev y.1 p' ≠ 0 := fun y k => h0 y (by rw [(h' y).2, k, zero_div])
  refine ⟨p * q', q * p', fun y => ?_⟩
  have e1 : ev y.1 (q * p') = ev y.1 q * ev y.1 p' := by simp [ev]
  have e2 : ev y.1 (p * q') = ev y.1 p * ev y.1 q' := by simp [ev]
  rw [e1, e2]
  exact ⟨mul_ne_zero (h y).1 (a' y), by beta_reduce; rw [(h y).2, (h' y).2, div_div_div_eq]⟩

theorem Reg.sum {J : Type} (T : Finset J) {f : J → Basic E H → ℝ} (h : ∀ j, Reg E H (f j)) : Reg E H fun y => ∑ j ∈ T, f j y := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using Reg.const (E := E) (H := H) 0
  | insert a T ha ih => simpa only [Finset.sum_insert ha] using (h a).add ih

/-- a regular function has its values in each field that contains the point -/
theorem Reg.mem {f : Basic E H → ℝ} (hf : Reg E H f) (L : Subfield ℝ) (y : Basic E H) (hy : ∀ i, y.1 i ∈ L) : f y ∈ L := by
  obtain ⟨p, q, h⟩ := hf
  have m : ∀ p : MvPolynomial s ℚ, ev y.1 p ∈ L := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simpa [ev] using SubfieldClass.ratCast_mem L a
    | add p q hp hq => simpa [ev] using L.add_mem hp hq
    | mul_X p i hp => simpa [ev] using L.mul_mem hp (hy i)
  rw [(h y).2]; exact L.div_mem (m p) (m q)

/-- THE GRAPH OF FINITELY MANY REGULAR FUNCTIONS IS A BASIC SET -/
theorem graph {m : Type} [Fintype m] (f : m → Basic E H → ℝ) (hf : ∀ j, Reg E H (f j)) :
    ∃ (E' H' : Finset (MvPolynomial (s ⊕ m) ℚ)) (Γ : Basic E H ≃ Basic E' H'), ∀ y, (Γ y).1 = Sum.elim y.1 fun j => f j y := by
  classical
  choose p q hpq using hf
  let R : MvPolynomial s ℚ → MvPolynomial (s ⊕ m) ℚ := MvPolynomial.rename Sum.inl
  have eR : ∀ (Y : s ⊕ m → ℝ) (g : MvPolynomial s ℚ), ev Y (R g) = ev (Y ∘ Sum.inl) g := fun Y g => by
    simp only [ev, R]; exact MvPolynomial.aeval_rename _ _ _
  let w : m → MvPolynomial (s ⊕ m) ℚ := fun j => R (q j) * MvPolynomial.X (.inr j) - R (p j)
  have ew : ∀ (Y : s ⊕ m → ℝ) j, ev Y (w j) = ev (Y ∘ Sum.inl) (q j) * Y (.inr j) - ev (Y ∘ Sum.inl) (p j) := fun Y j => by
    rw [← eR, ← eR]; simp [ev, w]
  have mem : ∀ Y : s ⊕ m → ℝ, Y ∈ Basic (E.image R ∪ Finset.univ.image w) (H.image R) ↔ ∃ h : (Y ∘ Sum.inl) ∈ Basic E H, ∀ j, Y (.inr j) = f j ⟨_, h⟩ := by
    intro Y
    constructor
    · rintro ⟨h1, h2⟩
      have h : (Y ∘ Sum.inl) ∈ Basic E H := by
        refine ⟨fun g hg => ?_, fun g hg => ?_⟩
        · rw [← eR]; exact h1 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hg))
        · rw [← eR]; exact h2 _ (Finset.mem_image_of_mem _ hg)
      refine ⟨h, fun j => ?_⟩
      have k := h1 (w j) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
      rw [ew] at k
      rw [(hpq j ⟨_, h⟩).2, eq_div_iff (hpq j ⟨_, h⟩).1]
      show Y (.inr j) * ev (Y ∘ Sum.inl) (q j) = ev (Y ∘ Sum.inl) (p j)
      linarith
    · rintro ⟨h, k⟩
      refine ⟨fun g hg => ?_, fun g hg => ?_⟩
      · rcases Finset.mem_union.1 hg with a | a
        · obtain ⟨g', hg', rfl⟩ := Finset.mem_image.1 a
          rw [eR]; exact h.1 g' hg'
        · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 a
          rw [ew, k j, (hpq j ⟨_, h⟩).2]
          have := (hpq j ⟨_, h⟩).1
          show ev (Y ∘ Sum.inl) (q j) * (ev (Y ∘ Sum.inl) (p j) / ev (Y ∘ Sum.inl) (q j)) - ev (Y ∘ Sum.inl) (p j) = 0
          rw [mul_div_cancel₀ _ this, sub_self]
      · obtain ⟨g', hg', rfl⟩ := Finset.mem_image.1 hg
        rw [eR]; exact h.2 g' hg'
  refine ⟨_, _, ⟨fun y => ⟨Sum.elim y.1 fun j => f j y, (mem _).2 ⟨by simpa using y.2, fun j => rfl⟩⟩, fun Y => ⟨Y.1 ∘ Sum.inl, ((mem _).1 Y.2).1⟩, fun y => Subtype.ext (by funext i; rfl), fun Y => Subtype.ext ?_⟩, fun y => rfl⟩
  obtain ⟨h, k⟩ := (mem _).1 Y.2
  funext i
  rcases i with i | j
  · rfl
  · exact (k j).symm

end PT4.Fp
