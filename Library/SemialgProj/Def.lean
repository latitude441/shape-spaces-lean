/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Restriction.Defs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

SEMIALGEBRAIC OVER ℚ. The definition, the equality with the Boolean combinations, and PART 1: a finite union of basic sets is the projection of ONE basic set with one more coordinate.

(Signs, `sa_iff_det`.) S is semialgebraic over ℚ if and only if there are finitely many polynomials c over ℚ so that membership in S depends only on the signs of the c(x). "Only if": take all polynomials of the pieces. "If": for each list ε of signs that is taken by a point of S, the set {x | sign c(x) = ε c for all c} is basic (c = 0, c > 0, or -c > 0); S is the union of these finitely many sets. The Boolean operations follow at once from this form. (Part 1, `union_proj`.) Let B_1, .., B_m be basic with equations f in E_i and inequalities g > 0, g in P_i. One more variable t; q_i(t) = product of (t - k), k ≠ i. The system: product of all (t - k) = 0; f · q_i(t) = 0 for f in E_i; g · q_i(t)² + (t - i)² > 0 for g in P_i. For t = i it says exactly x in B_i, because q_i(i) ≠ 0 and, for i' ≠ i, q_i'(i) = 0 and (i - i')² > 0.

Notes on the statements. `SemiAlg S`: S is the union of a finite set of basic sets, each {x | f x = 0 for f in E, g x > 0 for g in P} with E, P finite sets of polynomials over ℚ; ν is any type of coordinates. The empty set is semialgebraic (the empty union) and it is also basic. `Comb` is the smallest family with the sets {f = 0}, {f > 0} that is closed under complement and the union of two sets. `Option ν` is the set of coordinates ν with one more coordinate `none`; the projection is x ↦ x ∘ some.

=== STATEMENTS
* SemiAlg, Det : Definitions: `SemiAlg S`: S is a finite union of basic sets over Q.
* cell_basic : The points with the signs of x
* preim : The preimage under a polynomial map over ℚ
* preimX : The preimage under a choice of coordinates
-/

/-! # Semialg proj: def

An extract: this file holds only a part of the declarations of a larger file. -/

open MvPolynomial

namespace PT4.Sa

open PT4.G (Basic Reg)

variable {ν μ : Type}

/-- S is semialgebraic over ℚ: a finite union of basic sets -/
def SemiAlg (S : Set (ν → ℝ)) : Prop := ∃ F : Set (Set (ν → ℝ)), F.Finite ∧ (∀ B ∈ F, Basic B) ∧ S = ⋃₀ F

/-- two reals with one sign -/
def Same (a b : ℝ) : Prop := (a = 0 ↔ b = 0) ∧ (0 < a ↔ 0 < b)

theorem Same.symm {a b : ℝ} (h : Same a b) : Same b a := ⟨h.1.symm, h.2.symm⟩

/-- membership in S depends only on the signs of the polynomials in C -/
def Det (C : Finset (MvPolynomial ν ℚ)) (S : Set (ν → ℝ)) : Prop := ∀ x y : ν → ℝ, (∀ c ∈ C, Same (aeval x c) (aeval y c)) → x ∈ S → y ∈ S

theorem Det.compl {C : Finset (MvPolynomial ν ℚ)} {S : Set (ν → ℝ)} (h : Det C S) : Det C Sᶜ := fun x y k hx hy => hx (h y x (fun c hc => (k c hc).symm) hy)

theorem basic_det {S : Set (ν → ℝ)} (h : Basic S) : ∃ C, Det C S := by
  classical
  obtain ⟨E, P, rfl⟩ := h
  exact ⟨E ∪ P, fun x y k hx => ⟨fun f hf => (k f (Finset.mem_union_left _ hf)).1.1 (hx.1 f hf), fun f hf => (k f (Finset.mem_union_right _ hf)).2.1 (hx.2 f hf)⟩⟩

theorem sa_det {S : Set (ν → ℝ)} (h : SemiAlg S) : ∃ C, Det C S := by
  classical
  obtain ⟨F, hF, hB, rfl⟩ := h
  choose! C hC using fun B hB' => basic_det (hB B hB')
  refine ⟨hF.toFinset.biUnion C, fun x y k => ?_⟩
  rintro ⟨B, hB', hx⟩
  exact ⟨B, hB', hC B hB' x y (fun c hc => k c (Finset.mem_biUnion.2 ⟨B, hF.mem_toFinset.2 hB', hc⟩)) hx⟩

/-- the points with the signs of x -/
theorem cell_basic (C : Finset (MvPolynomial ν ℚ)) (Z P : Finset (MvPolynomial ν ℚ)) :
    Basic {y : ν → ℝ | ∀ c ∈ C, (c ∈ Z ↔ aeval y c = 0) ∧ (c ∈ P ↔ 0 < aeval y c)} := by
  classical
  by_cases hd : ∃ c ∈ C, c ∈ Z ∧ c ∈ P
  · obtain ⟨c, hc, h1, h2⟩ := hd
    refine ⟨{1}, ∅, ?_⟩
    ext y
    simp only [Set.mem_ofPred_eq, Finset.mem_singleton, forall_eq, map_one, one_ne_zero, false_and, iff_false]
    intro h
    have h3 := (h c hc).1.1 h1
    have h4 := (h c hc).2.1 h2
    linarith
  · push Not at hd
    refine ⟨C.filter (· ∈ Z), C.filter (· ∈ P) ∪ (C.filter fun c => c ∉ Z ∧ c ∉ P).image fun c => -c, ?_⟩
    ext y
    simp only [Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
    constructor
    · intro h
      refine ⟨fun c hc => (h c hc.1).1.1 hc.2, ?_⟩
      rintro _ (hc | ⟨c, ⟨hc, h1, h2⟩, rfl⟩)
      · exact (h _ hc.1).2.1 hc.2
      · have h3 : aeval y c ≠ 0 := fun h' => h1 ((h c hc).1.2 h')
        have h4 : ¬ 0 < aeval y c := fun h' => h2 ((h c hc).2.2 h')
        rw [map_neg]
        have := lt_of_le_of_ne (not_lt.1 h4) h3
        linarith
    · rintro ⟨h1, h2⟩ c hc
      by_cases hz : c ∈ Z
      · have h3 := h1 c ⟨hc, hz⟩
        have h4 := hd c hc hz
        simp [hz, h3, h4]
      · by_cases hp : c ∈ P
        · have h3 := h2 c (Or.inl ⟨hc, hp⟩)
          simp [hz, hp, h3, h3.ne']
        · have h3 := h2 (-c) (Or.inr ⟨c, ⟨hc, hz, hp⟩, rfl⟩)
          rw [map_neg] at h3
          have h4 : aeval y c < 0 := by linarith
          simp [hz, hp, h4.ne, h4.le]

theorem det_sa {C : Finset (MvPolynomial ν ℚ)} {S : Set (ν → ℝ)} (h : Det C S) : SemiAlg S := by
  classical
  let cell : Finset (MvPolynomial ν ℚ) × Finset (MvPolynomial ν ℚ) → Set (ν → ℝ) := fun q => {y | ∀ c ∈ C, (c ∈ q.1 ↔ aeval y c = 0) ∧ (c ∈ q.2 ↔ 0 < aeval y c)}
  refine ⟨{B | ∃ q ∈ C.powerset ×ˢ C.powerset, B = cell q ∧ (S ∩ cell q).Nonempty}, ?_, ?_, ?_⟩
  · refine ((C.powerset ×ˢ C.powerset).finite_toSet.image cell).subset ?_
    rintro _ ⟨q, hq, rfl, -⟩
    exact ⟨q, hq, rfl⟩
  · rintro _ ⟨q, -, rfl, -⟩
    exact cell_basic C q.1 q.2
  · ext x
    constructor
    · intro hx
      have h1 : x ∈ cell (C.filter fun c => aeval x c = 0, C.filter fun c => 0 < aeval x c) := fun c hc => by simp [hc]
      exact ⟨_, ⟨(C.filter fun c => aeval x c = 0, C.filter fun c => 0 < aeval x c), by simp, rfl, x, hx, h1⟩, h1⟩
    · rintro ⟨_, ⟨q, -, rfl, z, hz, hz'⟩, hx⟩
      exact h z x (fun c hc => ⟨(hz' c hc).1.symm.trans (hx c hc).1, (hz' c hc).2.symm.trans (hx c hc).2⟩) hz

theorem Basic.sa {S : Set (ν → ℝ)} (h : Basic S) : SemiAlg S := ⟨{S}, Set.finite_singleton S, by rintro _ rfl; exact h, by simp⟩

theorem SemiAlg.compl {S : Set (ν → ℝ)} (h : SemiAlg S) : SemiAlg Sᶜ := by
  obtain ⟨C, hC⟩ := sa_det h
  exact det_sa hC.compl

theorem SemiAlg.union {S T : Set (ν → ℝ)} (h : SemiAlg S) (h' : SemiAlg T) : SemiAlg (S ∪ T) := by
  obtain ⟨F, h1, h2, rfl⟩ := h
  obtain ⟨F', h1', h2', rfl⟩ := h'
  exact ⟨F ∪ F', h1.union h1', fun B hB => hB.elim (h2 B) (h2' B), (Set.sUnion_union F F').symm⟩

theorem SemiAlg.inter {S T : Set (ν → ℝ)} (h : SemiAlg S) (h' : SemiAlg T) : SemiAlg (S ∩ T) := by
  have := (h.compl.union h'.compl).compl
  rwa [Set.compl_union, compl_compl, compl_compl] at this

theorem sa_zero (f : MvPolynomial ν ℚ) : SemiAlg {x : ν → ℝ | aeval x f = 0} := Basic.sa ⟨{f}, ∅, by ext; simp⟩

theorem sa_pos (f : MvPolynomial ν ℚ) : SemiAlg {x : ν → ℝ | 0 < aeval x f} := Basic.sa ⟨∅, {f}, by ext; simp⟩

theorem sa_empty : SemiAlg (∅ : Set (ν → ℝ)) := ⟨∅, Set.finite_empty, by simp, by simp⟩

theorem sa_univ : SemiAlg (Set.univ : Set (ν → ℝ)) := by simpa using (sa_empty (ν := ν)).compl

theorem SemiAlg.iInter {κ : Type} [Finite κ] {S : κ → Set (ν → ℝ)} (h : ∀ k, SemiAlg (S k)) : SemiAlg (⋂ k, S k) := by
  classical
  have key : ∀ s : Finset κ, SemiAlg (⋂ k ∈ s, S k) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using sa_univ
    | insert a s _ ih => rw [Finset.set_biInter_insert]; exact (h a).inter ih
  have := Fintype.ofFinite κ
  simpa using key Finset.univ

/-- the preimage under a polynomial map over ℚ -/
theorem SemiAlg.preim {S : Set (μ → ℝ)} (h : SemiAlg S) (f : μ → MvPolynomial ν ℚ) : SemiAlg {x : ν → ℝ | (fun i => aeval x (f i)) ∈ S} := by
  classical
  obtain ⟨C, hC⟩ := sa_det h
  refine det_sa (C := C.image (bind₁ f)) fun x y k => hC _ _ fun c hc => ?_
  have := k _ (Finset.mem_image_of_mem _ hc)
  rwa [aeval_bind₁, aeval_bind₁] at this

/-- the preimage under a choice of coordinates -/
theorem SemiAlg.preimX {S : Set (μ → ℝ)} (h : SemiAlg S) (f : μ → ν) : SemiAlg {x : ν → ℝ | (fun i => x (f i)) ∈ S} := by simpa using h.preim fun i => X (f i)

end PT4.Sa
