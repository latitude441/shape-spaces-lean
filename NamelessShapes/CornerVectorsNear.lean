/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.CutVectors

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # Hand proof and fidelity statement

The corner vectors (Section 3.4): the properties of the list persist under small changes, for every list

=== HAND PROOF
Let `a` be a finite list of vectors `a^r` with positive entries such that `P(a) = {z ≥ 0, ⟨a^r, z⟩ ≥ 1}` is simple and each of its inequalities gives a facet. We show that each of the three properties holds for all lists `α` in a neighbourhood of `a`. A neighbourhood contains a box, and this gives the number `δ`.
Positive entries: these are finitely many open conditions.
Facets. Let `z` be a point of `P(a)` at which exactly one inequality is an equality. If this is `z_s = 0`, then `⟨a^r, z⟩ > 1` for all `r`, and the same point `z` serves for all `α` near `a`. If it is `⟨a^r, z⟩ = 1`, then `z` has positive coordinates and `⟨a^q, z⟩ > 1` for `q ≠ r`. For `α` near `a` the number `⟨α^r, z⟩` is positive and `⟨α^q, z⟩ > ⟨α^r, z⟩` for `q ≠ r`. So the point `z / ⟨α^r, z⟩` serves for `α`.
Simple. There are finitely many sets `T` of inequalities, so it is enough to find for each `T` a neighbourhood of `a` such that for `α` in it and `z` in `P(α)` with the set `T` of equalities the linear parts of `T` at `α` are independent. If the linear parts of `T` at `a` are independent, then they are independent for all `α` near `a`, because independence is an open condition. Suppose that they are dependent at `a`. Then `T` contains some `⟨a^r, z⟩ ≥ 1`, because different coordinates are independent. No `z` in `P(a)` has equality in all members of `T`, because `P(a)` is simple. Let `m > 0` be smaller than all entries of `a^r`. If all entries of `α^r` are larger than `m` and `z` is in `P(α)` with `⟨α^r, z⟩ = 1`, then `m z_s ≤ 1` for all `s`. So `z` is in the compact box `[0, 1/m]^D`. The pairs `(α, z)` with `z` in this box and in `P(α)`, and with equality in all members of `T`, form a closed set. Its projection to the lists `α` is closed, because the box is compact, and it does not contain `a`. So no `z` in `P(α)` has the set `T` of equalities if `α` is near `a`.

=== FIDELITY
Printed (Section 3.4): "there are for each `R ≥ 4` vectors `a^1, …, a^R` with positive entries such that the polyhedron `{z ≥ 0, ⟨a^r, z⟩ ≥ 1}` is simple and each of its `d - 1 + R` inequalities gives a facet. These properties persist under sufficiently small changes of the vectors `a^r`."
Lean: `corner_vectors_persist` is the second sentence, for every list with these properties. `D` is the number `d - 1`, and the cuts are named by a finite set `ι`; there is no lower bound for `D` or for the number of cuts. The words `cutPolyhedron`, `IsSimpleList` and `AllFacets` are those of `CutVectors.lean`: "simple" means that at each point the linear parts of the inequalities that are equalities there are linearly independent, and "gives a facet" means that some point of the polyhedron has equality in this inequality only. "Sufficiently small": there is `δ > 0` such that each real list whose entries differ by less than `δ` from those of `a` has the three properties. The list `a` can be real; the paper has rational entries. The first printed sentence and (3.5) are `cut_vectors`.

Reader verdict (the Lean statements were read without the printed text, and then compared with it): `corner_vectors_persist` STRONGER.
-/

open Filter Topology

namespace NamelessShapes.CutVectors

variable {D : ℕ} {ι : Type} [Fintype ι]

omit [Fintype ι] in
/-- the pairing of the row `r` with `z` depends continuously on the list -/
theorem continuous_row (r : ι) : Continuous fun p : (ι → Fin D → ℝ) × (Fin D → ℝ) => ∑ s, p.1 r s * p.2 s := by fun_prop

/-- "each inequality gives a facet" holds for all lists near a list with this property -/
theorem allFacets_near {a : ι → Fin D → ℝ} (h : AllFacets a) : ∀ᶠ α in 𝓝 a, AllFacets α := by
  classical
  have ct : ∀ (z : Fin D → ℝ) r, Continuous fun α : ι → Fin D → ℝ => ∑ s, α r s * z s := fun z r => by fun_prop
  refine eventually_all.2 fun c => ?_
  obtain ⟨z, hz, t, o⟩ := h c
  rcases c with s | r
  · have e : ∀ᶠ α in 𝓝 a, ∀ r, 1 < ∑ s, α r s * z s := eventually_all.2 fun r =>
      (isOpen_lt continuous_const (ct z r)).mem_nhds (lt_of_le_of_ne (hz.2 r) fun q => o (.inr r) (by simp) q.symm)
    filter_upwards [e] with α hα
    refine ⟨z, ⟨hz.1, fun r => (hα r).le⟩, t, ?_⟩
    rintro (s' | r) n
    · exact o (.inl s') n
    · exact (hα r).ne'
  · have t' : ∑ s, a r s * z s = 1 := t
    have zp : ∀ s, 0 < z s := fun s => lt_of_le_of_ne (hz.1 s) fun q => o (.inl s) (by simp) q.symm
    have e0 : ∀ᶠ α in 𝓝 a, 0 < ∑ s, α r s * z s :=
      (isOpen_lt continuous_const (ct z r)).mem_nhds (by show 0 < ∑ s, a r s * z s; rw [t']; exact one_pos)
    have e : ∀ᶠ α in 𝓝 a, ∀ q, q ≠ r → ∑ s, α r s * z s < ∑ s, α q s * z s := eventually_all.2 fun q =>
      eventually_imp_distrib_left.2 fun n => (isOpen_lt (ct z r) (ct z q)).mem_nhds (by
        show ∑ s, a r s * z s < ∑ s, a q s * z s
        rw [t']; exact lt_of_le_of_ne (hz.2 q) fun w => o (.inr q) (by simpa using n) w.symm)
    filter_upwards [e0, e] with α h0 hα
    have sc : ∀ q, ∑ s, α q s * (z s / ∑ s, α r s * z s) = (∑ s, α q s * z s) / ∑ s, α r s * z s := fun q => by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun s _ => by ring
    have g : ∀ q, q ≠ r → 1 < ∑ s, α q s * (z s / ∑ s, α r s * z s) := fun q n => by
      rw [sc, one_lt_div h0]; exact hα q n
    have g' : ∑ s, α r s * (z s / ∑ s, α r s * z s) = 1 := by rw [sc]; exact div_self h0.ne'
    refine ⟨fun s => z s / ∑ s, α r s * z s, ⟨fun s => (div_pos (zp s) h0).le, fun q => ?_⟩, g', ?_⟩
    · by_cases n : q = r
      · rw [n]; exact g'.ge
      · exact (g q n).le
    · rintro (s | q) n
      · exact (div_pos (zp s) h0).ne'
      · exact (g q fun w => n (by rw [w])).ne'

/-- "simple" holds for all lists near a simple list with positive entries -/
theorem isSimpleList_near {a : ι → Fin D → ℝ} (hp : ∀ r s, 0 < a r s) (h : IsSimpleList a) : ∀ᶠ α in 𝓝 a, IsSimpleList α := by
  classical
  have key : ∀ T : Set (Fin D ⊕ ι), ∀ᶠ α in 𝓝 a, ∀ z ∈ cutPolyhedron α, {c | Tight α z c} = T → LinearIndepOn ℝ (linearPart α) T := by
    intro T
    by_cases i : LinearIndepOn ℝ (linearPart a) T
    · -- independence is an open condition
      have c : Continuous fun (α : ι → Fin D → ℝ) (c : T) => linearPart α c := by
        refine continuous_pi fun c => ?_
        rcases c with ⟨s | r, hc⟩
        · exact continuous_const
        · exact continuous_apply r
      have e : ∀ᶠ α in 𝓝 a, LinearIndepOn ℝ (linearPart α) T := (isOpen_setOfPred_linearIndependent.preimage c).mem_nhds i
      filter_upwards [e] with α hα z _ _ using hα
    · -- some cut is in `T`
      obtain ⟨r, hr⟩ : ∃ r, Sum.inr r ∈ T := by
        by_contra n
        push Not at n
        refine i ?_
        have b : LinearIndependent ℝ fun s : Fin D => (Pi.single s 1 : Fin D → ℝ) := Pi.linearIndependent_single_one (Fin D) ℝ
        have b' : LinearIndepOn ℝ (linearPart a) (Set.range (Sum.inl : Fin D → Fin D ⊕ ι)) :=
          (linearIndepOn_range_iff Sum.inl_injective _).2 b
        refine b'.mono ?_
        rintro (s | r) hc
        · exact ⟨s, rfl⟩
        · exact absurd hc (n r)
      obtain ⟨m, m0, hm⟩ : ∃ m : ℝ, 0 < m ∧ ∀ s, m < a r s := by
        have e : ∀ᶠ m in 𝓝[>] (0 : ℝ), ∀ s, m < a r s := eventually_all.2 fun s => nhdsWithin_le_nhds (Iio_mem_nhds (hp r s))
        obtain ⟨m, h1, h2⟩ := (e.and self_mem_nhdsWithin).exists
        exact ⟨m, h2, h1⟩
      let B : Set (Fin D → ℝ) := Set.Icc 0 fun _ => 1 / m
      let C : Set ((ι → Fin D → ℝ) × (Fin D → ℝ)) := {p | p.2 ∈ B ∧ p.2 ∈ cutPolyhedron p.1 ∧ ∀ c ∈ T, Tight p.1 p.2 c}
      have cC : IsClosed C := by
        have c1 : IsClosed {p : (ι → Fin D → ℝ) × (Fin D → ℝ) | p.2 ∈ B} := isClosed_Icc.preimage continuous_snd
        have c2 : IsClosed {p : (ι → Fin D → ℝ) × (Fin D → ℝ) | ∀ s, 0 ≤ p.2 s} := by
          rw [Set.ofPred_forall]
          exact isClosed_iInter fun s => isClosed_le continuous_const ((continuous_apply s).comp continuous_snd)
        have c3 : IsClosed {p : (ι → Fin D → ℝ) × (Fin D → ℝ) | ∀ r, 1 ≤ ∑ s, p.1 r s * p.2 s} := by
          rw [Set.ofPred_forall]
          exact isClosed_iInter fun r => isClosed_le continuous_const (continuous_row r)
        have c4 : IsClosed {p : (ι → Fin D → ℝ) × (Fin D → ℝ) | ∀ c : T, Tight p.1 p.2 c} := by
          rw [Set.ofPred_forall]
          refine isClosed_iInter fun c => ?_
          rcases c with ⟨s | r, _⟩
          · exact isClosed_eq ((continuous_apply s).comp continuous_snd) continuous_const
          · exact isClosed_eq (continuous_row r) continuous_const
        have e : C = {p | p.2 ∈ B} ∩ ({p | ∀ s, 0 ≤ p.2 s} ∩ {p | ∀ r, 1 ≤ ∑ s, p.1 r s * p.2 s} ∩ {p | ∀ c : T, Tight p.1 p.2 c}) := by
          ext p
          exact ⟨fun ⟨x, y, z⟩ => ⟨x, y, fun c => z c c.2⟩, fun ⟨x, y, z⟩ => ⟨x, y, fun c hc => z ⟨c, hc⟩⟩⟩
        rw [e]
        exact c1.inter ((c2.inter c3).inter c4)
      have cP : IsClosed (Prod.fst '' C) := by
        have k : IsCompact B := isCompact_Icc
        have e : Prod.fst '' C = Prod.fst '' {p : (ι → Fin D → ℝ) × B | (p.1, (p.2 : Fin D → ℝ)) ∈ C} := by
          ext α; constructor
          · rintro ⟨⟨α, z⟩, q, rfl⟩; exact ⟨(α, ⟨z, q.1⟩), q, rfl⟩
          · rintro ⟨⟨α, z⟩, q, rfl⟩; exact ⟨(α, z), q, rfl⟩
        have : CompactSpace B := isCompact_iff_compactSpace.1 k
        rw [e]
        exact isClosedMap_fst_of_compactSpace _ (cC.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
      have na : a ∉ Prod.fst '' C := by
        rintro ⟨⟨α, z⟩, ⟨-, q1, q2⟩, rfl⟩
        exact i ((h z q1).mono q2)
      have e1 : ∀ᶠ α in 𝓝 a, α ∉ Prod.fst '' C := cP.isOpen_compl.mem_nhds na
      have e2 : ∀ᶠ α in 𝓝 a, ∀ s, m < α r s := eventually_all.2 fun s =>
        (isOpen_lt continuous_const (by fun_prop : Continuous fun α : ι → Fin D → ℝ => α r s)).mem_nhds (hm s)
      filter_upwards [e1, e2] with α h1 h2 z hz ht
      refine absurd ⟨(α, z), ⟨⟨hz.1, fun s => ?_⟩, hz, fun c hc => ?_⟩, rfl⟩ h1
      · have t : ∑ s, α r s * z s = 1 := by
          have : Sum.inr r ∈ {c | Tight α z c} := ht ▸ hr
          exact this
        have l : α r s * z s ≤ 1 := t ▸ Finset.single_le_sum (f := fun s => α r s * z s)
          (fun s _ => mul_nonneg (m0.trans (h2 s)).le (hz.1 s)) (Finset.mem_univ s)
        show z s ≤ 1 / m
        rw [le_div_iff₀ m0]
        nlinarith [hz.1 s, h2 s]
      · have : c ∈ {c | Tight α z c} := ht ▸ hc
        exact this
  filter_upwards [eventually_all.2 key] with α hα z hz using hα _ z hz rfl

/-- **The corner vectors: stability.** Let `a` be a finite list of vectors with positive entries such that the polyhedron `{z ≥ 0, ⟨a^r,z⟩ ≥ 1}` is simple and each of its inequalities gives a facet.
Then there is `δ > 0` such that every list whose entries differ by less than `δ` from those of `a` has the same three properties. -/
theorem corner_vectors_persist (a : ι → Fin D → ℝ) (hp : ∀ r s, 0 < a r s) (hs : IsSimpleList a) (hf : AllFacets a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ α : ι → Fin D → ℝ, (∀ r s, |α r s - a r s| < δ) → (∀ r s, 0 < α r s) ∧ IsSimpleList α ∧ AllFacets α := by
  have e : ∀ᶠ α in 𝓝 a, ∀ r s, 0 < α r s := eventually_all.2 fun r => eventually_all.2 fun s =>
    (isOpen_lt continuous_const (by fun_prop : Continuous fun α : ι → Fin D → ℝ => α r s)).mem_nhds (hp r s)
  obtain ⟨δ, d0, hδ⟩ := PT4.Pa.box (e.and ((isSimpleList_near hp hs).and (allFacets_near hf)))
  exact ⟨δ, d0, fun α h => hδ α h⟩

end NamelessShapes.CutVectors
