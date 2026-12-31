/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.ProjectiveStabilizer
public import NamelessShapes.BasicMaps

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # Hand proof and fidelity statement

Marked faces whose coordinates are basic maps

=== HAND PROOF
Let `ε_j` be the further coordinates of the basic map `y ↦ F_j(y)`. Let `S'` be the set of the points `(y, (ε_j(y), F_j(y))_j)`. It is given by the conditions of `S` and by the conditions of the graphs, so it is a basic set, and `y ↦ (y, (ε_j(y), F_j(y))_j)` is a homeomorphism `S → S'` whose inverse is a projection. `G` acts on `S'` by transport. For `g` in `G` the graph of `x ↦ g x` on `S'`, with the further coordinates of `g` on `S`, is given by the conditions: both points are in `S'`, and their
projections are in the graph of `g` on `S`. So `G` acts by basic maps. On `S'` the coordinates of `F_j` are coordinates of the point, so they are regular, and Theorem D with the clause on the names applies to `S'`.

=== FIDELITY
`theorem_D_basic_marks` has the hypotheses and conclusions of `theorem_D_names` with one change: the hypothesis that each coordinate of `F_j(y)` is a regular function on `S` is replaced by the weaker hypothesis that `y ↦ F_j(y)` is a basic map. Each regular map on a basic set is basic, so this contains Theorem D.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the text of the paper.
* `theorem_D_basic_marks` SAME as the stronger form of Theorem D, with basic coordinates and clause (iv).
-/


open Set Topology MvPolynomial

namespace NamelessShapes.Reflections

open NamelessShapes.Challenge NamelessShapes.Solution

/-! ### operations with basic sets -/

theorem basic_pull {ν μ : Type} {S : Set (ν → ℝ)} (h : IsBasic S) (u : ν → μ) : IsBasic {x : μ → ℝ | (fun n => x (u n)) ∈ S} := by
  classical
  obtain ⟨E, P, rfl⟩ := h
  refine ⟨E.image (rename u), P.image (rename u), Set.ext fun x => ?_⟩
  simp only [Set.mem_ofPred_eq, Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, aeval_rename]
  rfl

theorem basic_inter {ν : Type} {S T : Set (ν → ℝ)} (h : IsBasic S) (h' : IsBasic T) : IsBasic (S ∩ T) := by
  classical
  obtain ⟨E, P, rfl⟩ := h
  obtain ⟨E', P', rfl⟩ := h'
  refine ⟨E ∪ E', P ∪ P', Set.ext fun x => ?_⟩
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_union, or_imp, forall_and]
  tauto

theorem basic_iInter {ν J : Type} [Finite J] {S : J → Set (ν → ℝ)} (h : ∀ j, IsBasic (S j)) : IsBasic (⋂ j, S j) := by
  classical
  have := Fintype.ofFinite J
  choose E P hS using h
  refine ⟨Finset.univ.biUnion E, Finset.univ.biUnion P, Set.ext fun x => ?_⟩
  simp only [Set.mem_iInter, Finset.mem_biUnion, Finset.mem_univ, true_and, forall_exists_index, Set.mem_ofPred_eq]
  constructor
  · intro h
    exact ⟨fun f j hf => by have := h j; rw [hS j] at this; exact this.1 f hf, fun f j hf => by have := h j; rw [hS j] at this; exact this.2 f hf⟩
  · intro h j
    rw [hS j]; exact ⟨fun f hf => h.1 f j hf, fun f hf => h.2 f j hf⟩

/-- **Marked faces with basic coordinates.** Theorem D and its clause (iv) hold when the coordinates of the marked faces are basic maps on `S`; they need not be regular. -/
theorem theorem_D_basic_marks (d : ℕ) (hd : 4 ≤ d) (G : Type) [Group G] [Finite G] (ρ : G →* O d) (hρ : Function.Injective ρ)
    (ν : Type) [Finite ν] (S : Set (ν → ℝ)) [MulAction G S] (hS : IsBasic S) (hn : S.Nonempty) (hb : ActsByBasicMaps G S) (h11 : ∀ g, IsReflection (ρ g) → ∀ y : S, g • y ≠ y)
    (J : Type) [Finite J] [MulAction G J] (free : ∀ (h : G) (j : J), h • j = j → h = 1)
    (I : J → Type) [∀ j, Finite (I j)] (r : J → ℕ) (φ : ∀ j, I j → Fin (r j) → ℝ) (hr : ∀ j, r j < d) (hφ : ∀ j, IsPolytope (φ j))
    (F : ∀ j, S → Realization (φ j)) (hF : ∀ j, IsBasicMap fun (y : S) (p : I j × Fin (r j)) => (F j y).1 p.1 p.2)
    (eI : ∀ (h : G) (j : J), I (h • j) = I j) (er : ∀ (h : G) (j : J), r (h • j) = r j)
    (eφ : ∀ h j i a, φ (h • j) i a = φ j (cast (eI h j) i) (Fin.cast (er h j) a))
    (eF : ∀ h j y i a, (F (h • j) (h • y)).1 i a = (F j y).1 (cast (eI h j) i) (Fin.cast (er h j) a)) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (s : G ≃* Aut v) (Θ : ShapeSpace v ≃ₜ S) (W : S → Realization v) (e : ∀ j, I j → V),
      N < Fintype.card V ∧ IsPolytope v ∧ IsEquivariant ρ v s Θ W ∧ (∀ i j, i ≠ j → Disjoint (Set.range (e i)) (Set.range (e j))) ∧
      (∀ h j i, e (h • j) i = (s h : Equiv.Perm V) (e j (cast (eI h j) i))) ∧ (∀ (w : Realization v) j, IsMarkedFace (F j (Θ (cls w))).1 w.1 (e j)) ∧ NamesDetermine v := by
  classical
  choose Fc κ fκ ε εc Fb using hF
  -- the graph
  let ν' : Type := ν ⊕ (Σ j, κ j ⊕ (I j × Fin (r j)))
  let gr : S → ν' → ℝ := fun y => Sum.elim y.1 fun p => Sum.elim (ε p.1 y) (fun q => (F p.1 y).1 q.1 q.2) p.2
  let S' : Set (ν' → ℝ) := Set.range gr
  let U : ∀ j, ν ⊕ (κ j ⊕ (I j × Fin (r j))) → ν' := fun j => Sum.elim .inl fun q => .inr ⟨j, q⟩
  have eS' : S' = {x | (fun n => x (.inl n)) ∈ S} ∩ ⋂ j, {x | (fun n => x (U j n)) ∈ Set.range fun y : S => (Sum.elim y.1 (Sum.elim (ε j y) fun q => (F j y).1 q.1 q.2) : ν ⊕ (κ j ⊕ (I j × Fin (r j))) → ℝ)} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨y.2, fun j => ⟨y, funext fun n => ?_⟩⟩
      rcases n with n | n | n <;> rfl
    · rintro ⟨h1, h2⟩
      refine ⟨⟨_, h1⟩, funext fun n => ?_⟩
      rcases n with n | ⟨j, n⟩
      · rfl
      · obtain ⟨y, hy⟩ := h2 j
        have e : y = ⟨_, h1⟩ := Subtype.ext (funext fun n => congrFun hy (.inl n))
        subst e
        have := congrFun hy (.inr n)
        exact this
  have bS' : IsBasic S' := by rw [eS']; exact basic_inter (basic_pull hS _) (basic_iInter fun j => basic_pull (Fb j) _)
  have grc : Continuous gr := continuous_pi fun n => by
    rcases n with n | ⟨j, n | n⟩
    · exact (continuous_apply n).comp continuous_subtype_val
    · exact (continuous_apply n).comp (εc j)
    · exact (continuous_apply n).comp (Fc j)
  let ι : S ≃ₜ S' :=
    { toFun := fun y => ⟨gr y, y, rfl⟩
      invFun := fun x => ⟨fun n => x.1 (.inl n), by obtain ⟨y, hy⟩ := x.2; rw [← hy]; exact y.2⟩
      left_inv := fun y => rfl
      right_inv := by rintro ⟨_, y, rfl⟩; rfl
      continuous_toFun := grc.subtype_mk _
      continuous_invFun := by
        refine Continuous.subtype_mk (f := fun (x : S') (n : ν) => x.1 (.inl n)) (continuous_pi fun n => ?_) _
        exact (continuous_apply (Sum.inl n : ν')).comp continuous_subtype_val }
  let _ : MulAction G S' :=
    { smul := fun g x => ι (g • ι.symm x)
      one_smul := fun x => by show ι ((1 : G) • ι.symm x) = x; rw [one_smul, ι.apply_symm_apply]
      mul_smul := fun g h x => by show ι ((g * h) • ι.symm x) = ι (g • ι.symm (ι (h • ι.symm x))); rw [ι.symm_apply_apply, mul_smul] }
  have sm : ∀ (g : G) y, g • ι y = ι (g • y) := fun g y => by show ι (g • ι.symm (ι y)) = _; rw [ι.symm_apply_apply]
  have hb' : ActsByBasicMaps G S' := fun g => by
    obtain ⟨c, κ', fκ', ε', εc', b⟩ := hb g
    refine ⟨continuous_subtype_val.comp (ι.continuous.comp (((c.subtype_mk fun y => (g • y).2)).comp ι.symm.continuous)), κ', fκ', fun x => ε' (ι.symm x), εc'.comp ι.symm.continuous, ?_⟩
    have e : (Set.range fun x : S' => (Sum.elim x.1 (Sum.elim (ε' (ι.symm x)) (g • x : S').1) : ν' ⊕ (κ' ⊕ ν') → ℝ)) =
        ({x | (fun n => x (.inl n)) ∈ S'} ∩ {x | (fun n => x (.inr (.inr n))) ∈ S'}) ∩
          {x | (fun n => x ((Sum.elim (fun n => .inl (.inl n)) (Sum.elim (fun k => .inr (.inl k)) fun n => .inr (.inr (.inl n))) : ν ⊕ (κ' ⊕ ν) → ν' ⊕ (κ' ⊕ ν')) n)) ∈ Set.range fun y : S => (Sum.elim y.1 (Sum.elim (ε' y) (g • y : S).1) : ν ⊕ (κ' ⊕ ν) → ℝ)} := by
      ext x
      constructor
      · rintro ⟨x, rfl⟩
        obtain ⟨y, rfl⟩ := ι.surjective x
        refine ⟨⟨(ι y).2, (g • ι y).2⟩, y, funext fun n => ?_⟩
        rcases n with n | n | n
        · rfl
        · show ε' y n = ε' (ι.symm (ι y)) n; rw [ι.symm_apply_apply]
        · show (g • y : S).1 n = (g • ι y : S').1 (.inl n); rw [sm]; rfl
      · rintro ⟨⟨h1, h2⟩, y, hy⟩
        obtain ⟨y1, e1⟩ := h1
        obtain ⟨y2, e2⟩ := h2
        have a1 : y = y1 := Subtype.ext (funext fun n => (congrFun hy (.inl n)).trans (congrFun e1 (.inl n)).symm)
        have a2 : g • y = y2 := Subtype.ext (funext fun n => (congrFun hy (.inr (.inr n))).trans (congrFun e2 (.inl n)).symm)
        refine ⟨ι y, funext fun n => ?_⟩
        rcases n with n | n | n
        · rw [a1]; exact congrFun e1 n
        · show ε' (ι.symm (ι y)) n = _; rw [ι.symm_apply_apply]; exact congrFun hy (.inr (.inl n))
        · show (g • ι y : S').1 n = _; rw [sm, a2]; exact congrFun e2 n
    rw [e]
    exact basic_inter (basic_inter (basic_pull bS' _) (basic_pull bS' _)) (basic_pull b _)
  obtain ⟨V, fV, v, s, Θ, W, e, h1, h2, h3, h4, h5, h6, h7⟩ := theorem_D_names d hd G ρ hρ ν' S' bS' ⟨_, (ι ⟨_, hn.some_mem⟩).2⟩ hb' (fun g hg x hx => by
      obtain ⟨y, rfl⟩ := ι.surjective x
      rw [sm] at hx; exact h11 g hg y (ι.injective hx)) J free I r φ hr hφ (fun j x => F j (ι.symm x))
    (fun j i a => ⟨X (.inr ⟨j, .inr (i, a)⟩), 1, fun x => ⟨by simp, by
      obtain ⟨y, rfl⟩ := ι.surjective x
      show (F j (ι.symm (ι y))).1 i a = _
      rw [ι.symm_apply_apply, map_one, div_one, aeval_X]; rfl⟩⟩) eI er eφ (fun h j x i a => by
        obtain ⟨y, rfl⟩ := ι.surjective x
        rw [sm, ι.symm_apply_apply, ι.symm_apply_apply]; exact eF h j y i a) N
  refine ⟨V, fV, v, s, Θ.trans ι.symm, fun y => W (ι y), e, h1, h2, ⟨h3.continuous.comp ι.continuous, fun y => h3.inClass (ι y), fun g w w' hw => ?_, fun g y a => ?_⟩, h4, h5, h6, h7⟩
  · show ι.symm (Θ (cls w')) = g • ι.symm (Θ (cls w))
    rw [ι.symm_apply_eq, h3.equivariant g w w' hw, ← sm, ι.apply_symm_apply]
  · show _ = point ((W (ι (g • y))).1 _)
    rw [← sm]; exact h3.isometry g (ι y) a

end NamelessShapes.Reflections
