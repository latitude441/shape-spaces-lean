/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacetSteps.CornerRows

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # Hand proof and fidelity statement

The vectors of the cuts (Section 3.4, "Corner vectors")

=== HAND PROOF
Number the `R` cuts by `0, 1, 2, …` and let `a^r = (2^r, 2^(-r), …, 2^(-r))`. By Step 4.d of the companion paper (`MarkedFacetsShort.CornerCuts.corner_of_rows`) this list and all lists near it have positive entries, the polyhedron `T = {z ≥ 0, ⟨a^r, z⟩ ≥ 1}` is simple, and each of the `D + R` inequalities gives a facet.
Condition (B). Let `r₁ ≠ r₃`. A sum of two different powers of `2` is no power of `2`: if `i < k`, then `2^i + 2^k = 2^i (1 + 2^(k-i))` with an odd factor `> 1`. So `2^(r₁) + 2^(r₃) ≠ 2·2^(r₂)`, and the same holds for the powers of `1/2`, after a multiplication by a large power of `2`. So `a^(r₁)_s - 2a^(r₂)_s + a^(r₃)_s ≠ 0` for all `s`. These are finitely many open conditions, so they hold for all lists near this one also.

=== FIDELITY
`D ≥ 2` is the number `d - 1` of the paper (there `D ≥ 3`), and the cuts are named by a finite set `ι` with at least three elements (the paper has `R ≥ 4`). `cutPolyhedron a` is `{z ≥ 0, ⟨a^r, z⟩ ≥ 1}`. "Simple": at each point of it the linear parts of the inequalities that are equalities there are linearly independent. "Gives a facet": some point of the polyhedron satisfies this inequality with equality and all others strictly.
The conclusion: there are rational vectors, and a number `δ > 0`, such that every real list within `δ` has positive entries, a simple polyhedron with all `D + R` facets, and (B) for ALL `r₁, r₂, r₃` with `r₁ ≠ r₃`. The paper needs (B) for the slopes `0, 1/4, 1/2` of a free edge and for the slopes `0, o_i/2, o_i`, `1 ≤ i ≤ n`, of a mirror edge; these are triples of different cuts. So one start list serves for all of them, and the later choice in Lemma 3.4 near the start list keeps all properties. Stronger than the paper: no further change of the vectors is needed for (B).

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the text of the paper.
* `cut_vectors` STRONGER than the text of Section 3.4: (3.5) for all triples with `r₁ ≠ r₃`. It is about one start list and all lists near it.
-/

open Filter Topology MarkedFacetsShort.CornerCuts

namespace NamelessShapes.CutVectors

variable {D : ℕ} {ι : Type} [Fintype ι]

/-- the polyhedron `{z ≥ 0, ⟨a^r, z⟩ ≥ 1 for all r}` -/
def cutPolyhedron (a : ι → Fin D → ℝ) : Set (Fin D → ℝ) := {z | (∀ s, 0 ≤ z s) ∧ ∀ r, 1 ≤ ∑ s, a r s * z s}

/-- the inequality with the name `c` is an equality at `z`: `z_s = 0`, or `⟨a^r, z⟩ = 1` -/
def Tight (a : ι → Fin D → ℝ) (z : Fin D → ℝ) : Fin D ⊕ ι → Prop := Sum.elim (fun s => z s = 0) fun r => ∑ s, a r s * z s = 1

/-- the linear part of the inequality with the name `c` -/
def linearPart (a : ι → Fin D → ℝ) : Fin D ⊕ ι → Fin D → ℝ := Sum.elim (fun s => Pi.single s 1) a

/-- the polyhedron is simple -/
def IsSimpleList (a : ι → Fin D → ℝ) : Prop := ∀ z ∈ cutPolyhedron a, LinearIndepOn ℝ (linearPart a) {c | Tight a z c}

/-- each of the `D + R` inequalities gives a facet -/
def AllFacets (a : ι → Fin D → ℝ) : Prop := ∀ c, ∃ z ∈ cutPolyhedron a, Tight a z c ∧ ∀ c', c' ≠ c → ¬ Tight a z c'

/-- a sum of two different powers of 2 is no power of 2 -/
theorem two_pow_sum {i k : ℕ} (h : i ≠ k) (j : ℕ) : 2 ^ i + 2 ^ k ≠ 2 ^ j := by
  wlog q : i < k generalizing i k with H
  · rw [add_comm]; exact H h.symm (by omega)
  intro e
  obtain ⟨m, rfl⟩ : ∃ m, k = i + (m + 1) := ⟨k - i - 1, by omega⟩
  have e1 : 2 ^ i * (1 + 2 ^ (m + 1)) = 2 ^ j := by rw [← e]; ring
  have p0 : 0 < 2 ^ (i + (m + 1)) := by positivity
  have hj : i < j := (Nat.pow_lt_pow_iff_right one_lt_two).1 (by omega)
  obtain ⟨l, rfl⟩ : ∃ l, j = i + (l + 1) := ⟨j - i - 1, by omega⟩
  rw [pow_add 2 i (l + 1)] at e1
  have e2 := Nat.eq_of_mul_eq_mul_left (by positivity) e1
  rw [pow_succ, pow_succ] at e2
  omega

omit [Fintype ι] in
/-- (B) for the powers of `2` and of `1/2` -/
theorem row_B {k : ℕ} {n : ι → ℕ} (hn : Function.Injective n) {r₁ r₃ : ι} (h : r₁ ≠ r₃) (r₂ : ι) (s : Fin (k + 2)) : row n r₁ s - 2 * row n r₂ s + row n r₃ s ≠ 0 := by
  have h' : n r₁ ≠ n r₃ := fun e => h (hn e)
  intro e
  refine Fin.cases (fun e => ?_) (fun s e => ?_) s e
  · simp only [row, Fin.cons_zero] at e
    refine two_pow_sum h' (n r₂ + 1) ?_
    have : (2 : ℝ) ^ n r₁ + 2 ^ n r₃ = 2 ^ (n r₂ + 1) := by rw [pow_succ]; linarith
    exact_mod_cast this
  · simp only [row, Fin.cons_succ] at e
    -- multiply by 2^(n₁ + n₂ + n₃)
    have p1 : (2 : ℝ) ^ n r₁ ≠ 0 := by positivity
    have p2 : (2 : ℝ) ^ n r₂ ≠ 0 := by positivity
    have p3 : (2 : ℝ) ^ n r₃ ≠ 0 := by positivity
    field_simp at e
    refine two_pow_sum (i := n r₂ + n r₃) (k := n r₂ + n r₁) (by omega) (n r₁ + n r₃ + 1) ?_
    have : (2 : ℝ) ^ (n r₂ + n r₃) + 2 ^ (n r₂ + n r₁) = 2 ^ (n r₁ + n r₃ + 1) := by simp only [pow_add, pow_one]; linarith
    exact_mod_cast this

/-- **The vectors of the cuts.** For each `D ≥ 2` and each finite set of at least three cuts there are rational vectors `a^r` and `δ > 0` such that each real list within `δ` has positive entries, a simple polyhedron `{z ≥ 0, ⟨a^r,z⟩ ≥ 1}`
with a facet for each of its inequalities, and `a^(r₁)_s - 2 a^(r₂)_s + a^(r₃)_s ≠ 0` for all `s` and all `r₁, r₂, r₃` with `r₁ ≠ r₃`. -/
theorem cut_vectors (D : ℕ) (hD : 2 ≤ D) (ι : Type) [Fintype ι] (hι : 3 ≤ Fintype.card ι) :
    ∃ (a : ι → Fin D → ℚ) (δ : ℝ), 0 < δ ∧ ∀ α : ι → Fin D → ℝ, (∀ r s, |α r s - a r s| < δ) →
      (∀ r s, 0 < α r s) ∧ IsSimpleList α ∧ AllFacets α ∧ ∀ r₁ r₂ r₃, r₁ ≠ r₃ → ∀ s, α r₁ s - 2 * α r₂ s + α r₃ s ≠ 0 := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, D = k + 2 := ⟨D - 2, by omega⟩
  let μ := Fin (Fintype.card ι - 3)
  let e : Fin 3 ⊕ μ ≃ ι := (finSumFinEquiv.trans (finCongr (by omega))).trans (Fintype.equivFin ι).symm
  let n : ι → ℕ := fun r => Fintype.equivFin ι r
  have hn : Function.Injective n := fun r r' h => (Fintype.equivFin ι).injective (Fin.ext h)
  have n0 : ∀ i : Fin 3, n (e (.inl i)) = i := fun i => by simp only [n, e, Equiv.trans_apply, Equiv.apply_symm_apply]; rfl
  let a : ι → Fin (k + 2) → ℚ := fun r => Fin.cons ((2 : ℚ) ^ n r) fun _ => ((2 : ℚ) ^ n r)⁻¹
  have ha : (fun r s => (a r s : ℝ)) = row n := by
    funext r s
    refine Fin.cases ?_ (fun s => ?_) s <;> simp [a, row]
  have near : ∀ᶠ α in 𝓝 (row n : ι → Fin (k + 2) → ℝ), Rows n α ∧ ∀ r₁ r₂ r₃, r₁ ≠ r₃ → ∀ s, α r₁ s - 2 * α r₂ s + α r₃ s ≠ 0 := by
    refine (rows_open n (rows_row (k := k) n hn)).and ?_
    refine eventually_all.2 fun r₁ => eventually_all.2 fun r₂ => eventually_all.2 fun r₃ => eventually_imp_distrib_left.2 fun h => eventually_all.2 fun s => ?_
    have c : Continuous fun α : ι → Fin (k + 2) → ℝ => α r₁ s - 2 * α r₂ s + α r₃ s := by fun_prop
    exact (isOpen_ne_fun c continuous_const).mem_nhds (row_B hn h r₂ s)
  obtain ⟨δ, d0, hδ⟩ := PT4.Pa.box near
  refine ⟨a, δ, d0, fun α h => ?_⟩
  obtain ⟨h1, h2⟩ := hδ α fun r s => by rw [← ha]; exact h r s
  have C : PLM3.CornerOK fun r => α (e r) := corner_of_rows (n := fun r => n (e r)) (hn.comp e.injective) n0
    { pos := fun r s => h1.pos _ s
      up := fun r r' q => h1.up _ _ q
      down := fun r r' q => h1.down _ _ q
      conv := fun r r' r'' q q' => h1.conv _ _ _ q q'
      least := fun r => by
        obtain ⟨z, z0, hz⟩ := h1.least (e r)
        exact ⟨z, z0, fun r' q => hz _ fun q' => q (e.injective q')⟩ }
  refine ⟨h1.pos, fun z hz => ?_, ?_, h2⟩
  · -- the tight linear parts are independent
    refine linearIndepOn_iff''.2 fun t g ht g0 hs c _ => ?_
    have hs' : ∑ c, g c • linearPart α c = 0 := by
      rw [← hs]; exact (Finset.sum_subset (Finset.subset_univ t) fun c _ hc => by rw [g0 c hc, zero_smul]).symm
    rw [Fintype.sum_sum_type] at hs'
    have T : ∀ c, g c ≠ 0 → Tight α z c := fun c hc => ht (by by_contra q; exact hc (g0 c q))
    have key := C.simple z hz.1 (fun r => hz.2 (e r)) (fun s => g (.inl s)) (fun r => g (.inr (e r)))
      (fun s hs => by by_contra q; exact hs (T (.inl s) q)) (fun r hr => by by_contra q; exact hr (T (.inr (e r)) q)) fun s => by
        have h3 := congrFun hs' s
        simp only [linearPart, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h3
        rw [Finset.sum_eq_single s (fun b _ hb => by rw [Pi.single_eq_of_ne hb.symm, mul_zero]) (by simp), Pi.single_eq_same, mul_one] at h3
        rw [← h3]; congr 1
        exact Fintype.sum_equiv e _ _ fun r => rfl
    rcases c with s | r
    · exact key.1 s
    · have := key.2 (e.symm r); simpa using this
  · rintro (s | r)
    · obtain ⟨z, z1, z2, z3⟩ := C.fz s
      have z3' : ∀ r, 1 < ∑ s, α r s * z s := fun r => by have := z3 (e.symm r); simpa using this
      refine ⟨z, ⟨fun s' => ?_, fun r => (z3' r).le⟩, z1, ?_⟩
      · by_cases q : s' = s
        · rw [q, z1]
        · exact (z2 s' q).le
      · rintro (s' | r) q
        · exact (z2 s' fun q' => q (by rw [q'])).ne'
        · exact (z3' r).ne'
    · obtain ⟨z, z1, z2, z3⟩ := C.fa (e.symm r)
      simp only [Equiv.apply_symm_apply] at z2
      have z3' : ∀ r', r' ≠ r → 1 < ∑ s, α r' s * z s := fun r' q => by
        have := z3 (e.symm r') fun q' => q (e.symm.injective q'); simpa using this
      refine ⟨z, ⟨fun s' => (z1 s').le, fun r' => ?_⟩, z2, ?_⟩
      · by_cases q : r' = r
        · rw [q, z2]
        · exact (z3' r' q).le
      · rintro (s' | r') q
        · exact (z1 s').ne'
        · exact (z3' r' fun q' => q (by rw [q'])).ne'

end NamelessShapes.CutVectors
