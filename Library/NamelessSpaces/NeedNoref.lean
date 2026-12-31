/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MirrorNoncompact.Main
public import Library.GroupWithMarkedFaces.Main
public import Library.MirrorEverySpace.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # Nameless spaces: need noref

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PL.N2.NoRef

open Module

open PU6 (IsPolytope IsFace)

open PT4Fin (Eh hom face_vertex)

open PT4.G (Real Cls cl)

open PT4.MirC (IsRefl compact_mirror)

open scoped Classical

variable {V : Type} {d : ℕ}

/-- the change of the sign of the coordinate `i` -/
noncomputable def flip (i : Fin d) (x : Fin d → ℝ) : Fin d → ℝ := Function.update x i (-x i)

theorem flip_self (i : Fin d) (x : Fin d → ℝ) : flip i x i = -x i := Function.update_self ..

theorem flip_ne {i j : Fin d} (h : j ≠ i) (x : Fin d → ℝ) : flip i x j = x j := Function.update_of_ne h ..

/-- the same as an affine map, and its form -/
noncomputable def TL (i : Fin d) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) := LinearMap.id - (2 : ℝ) • (LinearMap.proj i : (Fin d → ℝ) →ₗ[ℝ] ℝ).smulRight (Pi.single i (1 : ℝ) : Fin d → ℝ)

noncomputable def TT (i : Fin d) : (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ) := (TL i).toAffineMap

def ff (i : Fin d) : Dual ℝ (Eh d) := (LinearMap.proj i : (Fin d → ℝ) →ₗ[ℝ] ℝ) ∘ₗ LinearMap.snd ℝ ℝ (Fin d → ℝ)

theorem TT_flip (i : Fin d) (x : Fin d → ℝ) : TT i x = flip i x := by
  funext j
  show x j - 2 * (x i * (Pi.single i (1 : ℝ) : Fin d → ℝ) j) = _
  rcases eq_or_ne j i with rfl | h
  · rw [flip_self, Pi.single_eq_same]; ring
  · rw [flip_ne h, Pi.single_eq_of_ne h]; ring

theorem TT_refl (i : Fin d) : IsRefl (TT i) (ff i) where
  hyper := ⟨Pi.single i 1, by show (Pi.single i (1 : ℝ) : Fin d → ℝ) i ≠ 0; rw [Pi.single_eq_same]; exact one_ne_zero⟩
  fix x hx := by
    have hx : x i = 0 := hx
    rw [TT_flip]; funext j
    rcases eq_or_ne j i with rfl | h
    · rw [flip_self, hx, neg_zero]
    · rw [flip_ne h]
  invol x := by
    rw [TT_flip, TT_flip]; funext j
    rcases eq_or_ne j i with rfl | h
    · rw [flip_self, flip_self, neg_neg]
    · rw [flip_ne h, flip_ne h]
  ne := ⟨Pi.single i 1, fun h => by
    have := congrFun h i
    rw [TT_flip, flip_self, Pi.single_eq_same] at this
    norm_num at this⟩

theorem form_split (g : Dual ℝ (Eh d)) (x : Fin d → ℝ) : g (1, x) = g (1, 0) + ∑ j, x j * g (0, Pi.single j 1) := by
  have : ((1, x) : Eh d) = (1, 0) + ∑ j, x j • ((0, Pi.single j 1) : Eh d) := by
    ext j
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  rw [this, map_add, map_sum]
  simp only [map_smul, smul_eq_mul]

theorem form_flip (g : Dual ℝ (Eh d)) (i : Fin d) (x : Fin d → ℝ) : g (1, flip i x) = g (1, x) - 2 * (x i * g (0, Pi.single i 1)) := by
  rw [form_split g x, form_split g (flip i x), ← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase (a := i) Finset.univ (fun j => x j * _) (Finset.mem_univ i), flip_self]
  rw [Finset.sum_congr rfl fun j hj => by rw [flip_ne (Finset.ne_of_mem_erase hj)]]
  ring

/-- no coordinate is 0 at all vertices -/
theorem not_flat {w : V → Fin d → ℝ} (hw : IsPolytope w) (i : Fin d) : ∃ k, w k i ≠ 0 := by
  by_contra h
  push Not at h
  have : affineSpan ℝ (Set.range w) ≤ (LinearMap.ker (LinearMap.proj i : (Fin d → ℝ) →ₗ[ℝ] ℝ)).toAffineSubspace := affineSpan_le.2 (by rintro _ ⟨k, rfl⟩; exact h k)
  rw [hw.1] at this
  have m : (Pi.single i 1 : Fin d → ℝ) ∈ (LinearMap.ker (LinearMap.proj i : (Fin d → ℝ) →ₗ[ℝ] ℝ)).toAffineSubspace := this (AffineSubspace.mem_top _ _ _)
  have m : (Pi.single i (1 : ℝ) : Fin d → ℝ) i = 0 := m
  rw [Pi.single_eq_same] at m; exact one_ne_zero m

/-- THE BOUND: a polytope with a compact shape space, with a realization whose vertices are permuted by all changes of signs of coordinates, has at most `2^d` vertices -/
theorem sign_bound [Fintype V] (hd : 1 ≤ d) {v : V → Fin d → ℝ} (hv : IsPolytope v) (hK : CompactSpace (Cls v)) (w : Real v) (hs : ∀ i k, ∃ j, w.1 j = flip i (w.1 k)) : Fintype.card V ≤ 2 ^ d := by
  have hw := w.2.1
  have winj : Function.Injective w.1 := hw.2.injective
  choose σ hσ using hs
  -- one coordinate
  have one : ∀ i, (∃ a, 0 < w.1 a i ∧ (∀ j, j ≠ i → w.1 a j = 0) ∧ ∀ k, 0 < w.1 k i → k = a) ∨ ∃ c, c ≠ 0 ∧ ∀ k, w.1 k i = c ∨ w.1 k i = -c := fun i => by
    rcases compact_mirror hv hK w (TT_refl i) (fun k => ⟨σ i k, by rw [TT_flip, hσ]⟩) with ⟨a, ha, ua⟩ | hA
    · left
      have ha : 0 < w.1 a i := ha
      have ua : ∀ k, 0 < w.1 k i → k = a := ua
      refine ⟨a, ha, fun j hj => ?_, ua⟩
      have e := ua (σ j a) (by rw [hσ, flip_ne hj.symm]; exact ha)
      have := congrFun (hσ j a) j
      rw [e, flip_self] at this; linarith
    · right
      have hA : PT4Fin.IsFacet w.1 {k | 0 ≤ w.1 k i} := hA
      obtain ⟨g, g0, gA⟩ := (PT4.G.face_iff _ _).1 hA.1
      have gA : ∀ k, 0 ≤ w.1 k i ↔ g (1, w.1 k) = 0 := fun k => by
        have := congrArg (fun Z => k ∈ Z) gA; simpa using this
      have other : ∀ k, ¬ 0 ≤ w.1 k i → 0 ≤ w.1 (σ i k) i := fun k hk => by rw [hσ, flip_self]; linarith [not_le.1 hk]
      have u0 : ∀ j, j ≠ i → g (0, Pi.single j 1) = 0 := fun j hj => by
        by_contra q
        have z : ∀ k, 0 ≤ w.1 k i → w.1 k j = 0 := fun k hk => by
          have h1 := (gA k).1 hk
          have h2 := (gA (σ j k)).1 (by rw [hσ, flip_ne hj.symm]; exact hk)
          rw [hσ, form_flip, h1] at h2
          exact (mul_eq_zero.1 (by linarith : w.1 k j * g (0, Pi.single j 1) = 0)).resolve_right q
        obtain ⟨k, hk⟩ := not_flat hw j
        apply hk
        by_cases c : 0 ≤ w.1 k i
        · exact z k c
        · have := z _ (other k c); rwa [hσ, flip_ne hj] at this
      have val : ∀ k, g (1, w.1 k) = g (1, 0) + w.1 k i * g (0, Pi.single i 1) := fun k => by
        rw [form_split, Finset.sum_eq_single i (fun j _ hj => by rw [u0 j hj, mul_zero]) (fun q => absurd (Finset.mem_univ i) q)]
      obtain ⟨k0, hk0⟩ := not_flat hw i
      obtain ⟨k1, hk1⟩ : ∃ k, 0 ≤ w.1 k i := by
        by_cases c : 0 ≤ w.1 k0 i
        exacts [⟨k0, c⟩, ⟨_, other k0 c⟩]
      have ui : g (0, Pi.single i 1) ≠ 0 := fun q => hA.2.1 (Set.eq_univ_of_forall fun k => by
        have h1 := (gA k1).1 hk1
        rw [val, q, mul_zero] at h1
        exact (gA k).2 (by rw [val, q, mul_zero]; exact h1))
      have on : ∀ k, 0 ≤ w.1 k i → w.1 k i = -g (1, 0) / g (0, Pi.single i 1) := fun k hk => by
        have := (gA k).1 hk
        rw [val] at this
        rw [eq_div_iff ui]; linarith
      have all : ∀ k, w.1 k i = -g (1, 0) / g (0, Pi.single i 1) ∨ w.1 k i = -(-g (1, 0) / g (0, Pi.single i 1)) := fun k => by
        by_cases c : 0 ≤ w.1 k i
        · exact Or.inl (on k c)
        · right
          have := on _ (other k c)
          rw [hσ, flip_self] at this; linarith
      refine ⟨_, fun q => hk0 ?_, all⟩
      rcases all k0 with h | h
      · rw [h, q]
      · rw [h, q, neg_zero]
  by_cases P : ∃ i, ∃ a, 0 < w.1 a i ∧ (∀ j, j ≠ i → w.1 a j = 0) ∧ ∀ k, 0 < w.1 k i → k = a
  · -- a cross-polytope
    obtain ⟨i0, a0, h1, h2, h3⟩ := P
    have allP : ∀ i, ∃ a, 0 < w.1 a i ∧ (∀ j, j ≠ i → w.1 a j = 0) ∧ ∀ k, 0 < w.1 k i → k = a := fun i => by
      rcases eq_or_ne i i0 with rfl | ne
      · exact ⟨a0, h1, h2, h3⟩
      rcases one i with h | ⟨c, c0, hc⟩
      · exact h
      · exfalso
        rcases hc a0 with q | q <;> rw [h2 i ne] at q
        · exact c0 q.symm
        · exact c0 (by linarith)
    choose a a1 a2 a3 using allP
    have nz : ∀ k, ∃ i, w.1 k i ≠ 0 := fun k => by
      by_contra q
      push Not at q
      have k0 : w.1 k = 0 := funext q
      obtain ⟨g, g0, gz⟩ := (PT4.G.face_iff _ _).1 (face_vertex w.1 hw.2 k)
      have gk : g (1, 0) = 0 := by
        have : k ∈ ({k} : Set V) := rfl
        rw [gz] at this; have this : g (1, w.1 k) = 0 := this; rwa [k0] at this
      let i : Fin d := ⟨0, hd⟩
      have e1 : ∀ x : V, (∀ j, j ≠ i → w.1 x j = 0) → g (1, w.1 x) = w.1 x i * g (0, Pi.single i 1) := fun x hx => by
        rw [form_split, gk, zero_add, Finset.sum_eq_single i (fun j _ hj => by rw [hx j hj, zero_mul]) (fun q => absurd (Finset.mem_univ i) q)]
      have p1 := g0 (a i)
      have p2 := g0 (σ i (a i))
      have p1 : 0 ≤ g (1, w.1 (a i)) := p1
      have p2 : 0 ≤ g (1, w.1 (σ i (a i))) := p2
      rw [e1 _ fun j hj => by rw [hσ, flip_ne hj]; exact a2 i j hj, hσ, flip_self] at p2
      have p3 := e1 _ (a2 i)
      have : g (1, w.1 (a i)) = 0 := le_antisymm (by linarith) p1
      have m : a i ∈ ({k} : Set V) := by rw [gz]; exact this
      have := a1 i
      rw [Set.mem_singleton_iff.1 m, q i] at this
      exact lt_irrefl _ this
    choose ι hι using nz
    have inj : Function.Injective fun k => (ι k, decide (0 < w.1 k (ι k))) := fun k l h => by
      have e : ι k = ι l := congrArg Prod.fst h
      have h' : decide (0 < w.1 k (ι k)) = decide (0 < w.1 l (ι l)) := congrArg Prod.snd h
      have h' : 0 < w.1 k (ι k) ↔ 0 < w.1 l (ι k) := by rw [e] at h' ⊢; simpa using h'
      by_cases q : 0 < w.1 k (ι k)
      · rw [a3 _ k q, a3 _ l (h'.1 q)]
      · have q' : ¬ 0 < w.1 l (ι k) := fun r => q (h'.2 r)
        have n1 : w.1 k (ι k) < 0 := lt_of_le_of_ne (not_lt.1 q) (hι k)
        have n2 : w.1 l (ι k) < 0 := lt_of_le_of_ne (not_lt.1 q') (by rw [e]; exact hι l)
        have b1 := a3 _ (σ (ι k) k) (by rw [hσ, flip_self]; linarith)
        have b2 := a3 _ (σ (ι k) l) (by rw [hσ, flip_self]; linarith)
        have b3 : flip (ι k) (w.1 k) = flip (ι k) (w.1 l) := by rw [← hσ, ← hσ, b1, b2]
        exact winj (by have := congrArg (flip (ι k)) b3; rwa [← TT_flip, ← TT_flip, ← TT_flip, ← TT_flip, (TT_refl _).invol, (TT_refl _).invol] at this)
    refine (Fintype.card_le_of_injective _ inj).trans ?_
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    rw [pow_succ]
    exact Nat.mul_le_mul_right 2 (Nat.lt_two_pow_self (n := e))
  · -- a cube
    have allF : ∀ i, ∃ c, c ≠ 0 ∧ ∀ k, w.1 k i = c ∨ w.1 k i = -c := fun i => (one i).resolve_left fun h => P ⟨i, h⟩
    choose c c0 hc using allF
    have inj : Function.Injective fun k : V => fun i : Fin d => decide (0 < w.1 k i) := fun k l h => winj (funext fun i => by
      have hi : decide (0 < w.1 k i) = decide (0 < w.1 l i) := congrFun h i
      have hi : 0 < w.1 k i ↔ 0 < w.1 l i := by simpa using hi
      rcases lt_or_gt_of_ne (c0 i) with q | q <;> rcases hc i k with a | a <;> rcases hc i l with b | b <;> rw [a, b] at hi ⊢ <;> exfalso
      · have := hi.2 (by linarith); linarith
      · have := hi.1 (by linarith); linarith
      · have := hi.1 (by linarith); linarith
      · have := hi.2 (by linarith); linarith)
    refine (Fintype.card_le_of_injective _ inj).trans (le_of_eq ?_)
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-! ### The group of the cube and Theorem D without (1.1) -/
/-- the vectors `± e_i` -/
def Ax (d : ℕ) : Set (PT4.Abs.Ed d) := {x | ∃ i, x = EuclideanSpace.single i (1 : ℝ) ∨ x = -EuclideanSpace.single i (1 : ℝ)}

/-- the group of all signed permutations of the coordinates: the linear isometries that permute the vectors `± e_i` -/
def cubeGroup (d : ℕ) : Subgroup (PT4.Abs.Ed d ≃ₗᵢ[ℝ] PT4.Abs.Ed d) where
  carrier := {r | ∀ x, r x ∈ Ax d ↔ x ∈ Ax d}
  one_mem' := fun x => Iff.rfl
  mul_mem' := fun {r s} hr hs x => (hr (s x)).trans (hs x)
  inv_mem' := fun {r} hr x => by
    rw [← hr (r⁻¹ x)]
    exact iff_of_eq (congrArg (· ∈ Ax d) (r.apply_symm_apply x))

theorem ax_fin (d : ℕ) : (Ax d).Finite := by
  have : Ax d ⊆ Set.range (fun i : Fin d => EuclideanSpace.single i (1 : ℝ)) ∪ Set.range (fun i : Fin d => -EuclideanSpace.single i (1 : ℝ)) := by
    rintro x ⟨i, h | h⟩
    exacts [Or.inl ⟨i, h.symm⟩, Or.inr ⟨i, h.symm⟩]
  exact ((Set.finite_range _).union (Set.finite_range _)).subset this

instance (d : ℕ) : Finite (cubeGroup d) := by
  haveI := (ax_fin d).to_subtype
  refine Finite.of_injective (fun (r : cubeGroup d) (i : Fin d) => (⟨r.1 (EuclideanSpace.single i 1), (r.2 _).2 ⟨i, Or.inl rfl⟩⟩ : Ax d)) fun r s h => ?_
  refine Subtype.ext (LinearIsometryEquiv.toLinearEquiv_injective (LinearEquiv.toLinearMap_injective ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.ext fun i => ?_)))
  have := congrArg Subtype.val (congrFun h i)
  simpa using this

/-- the change of the sign of the coordinate `i` as an isometry -/
noncomputable def flipI (i : Fin d) : PT4.Abs.Ed d ≃ₗᵢ[ℝ] PT4.Abs.Ed d := LinearIsometryEquiv.piLpCongrRight 2 fun j => if j = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

theorem flipI_apply (i : Fin d) (x : PT4.Abs.Ed d) (j : Fin d) : flipI i x j = if j = i then -x j else x j := by
  show (if j = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ : ℝ ≃ₗᵢ[ℝ] ℝ) (x j) = _
  split_ifs <;> rfl

theorem flipI_mem (i : Fin d) : flipI i ∈ cubeGroup d := by
  have sq : ∀ x, flipI i (flipI i x) = x := fun x => by ext j; rw [flipI_apply, flipI_apply]; split_ifs <;> simp
  have one : ∀ x ∈ Ax d, flipI i x ∈ Ax d := by
    have e : ∀ j, flipI i (EuclideanSpace.single j (1 : ℝ)) = if j = i then -EuclideanSpace.single j (1 : ℝ) else EuclideanSpace.single j (1 : ℝ) := fun j => by
      ext k
      rw [flipI_apply]
      by_cases h : j = i
      · subst h; rw [ite_eq_left rfl]
        by_cases k' : k = j <;> simp [k']
      · rw [ite_eq_right h]
        by_cases k' : k = i
        · subst k'; simp [Ne.symm h]
        · simp [k']
    rintro x ⟨j, rfl | rfl⟩
    · rw [e]; split_ifs; exacts [⟨j, Or.inr rfl⟩, ⟨j, Or.inl rfl⟩]
    · rw [map_neg, e]; split_ifs; exacts [⟨j, Or.inl (neg_neg _)⟩, ⟨j, Or.inr rfl⟩]
  exact fun x => ⟨fun h => by have := one _ h; rwa [sq] at this, one x⟩

/-- a polytope with the properties of Theorem D over a point has at most `2^d` vertices, if the group contains all changes of signs of coordinates -/
theorem point_bound (hd : 1 ≤ d) {G : Type} [Group G] (ρ : G →* (PT4.Abs.Ed d ≃ₗᵢ[ℝ] PT4.Abs.Ed d)) (hρ : ∀ i, ∃ g, ρ g = flipI i) {S : Type} [TopologicalSpace S] [CompactSpace S] [Subsingleton S] [Nonempty S] [MulAction G S]
    [Fintype V] {v : V → Fin d → ℝ} (hv : IsPolytope v) (s : G → Equiv.Perm V) (Θ : Cls v ≃ₜ S) (hW : PT4.Syd.Geo ρ S v s Θ) : Fintype.card V ≤ 2 ^ d := by
  obtain ⟨W, -, -, h⟩ := hW
  obtain ⟨y⟩ : Nonempty S := inferInstance
  haveI : CompactSpace (Cls v) := Θ.symm.compactSpace
  refine sign_bound hd hv inferInstance (W y) fun i k => ?_
  obtain ⟨g, hg⟩ := hρ i
  refine ⟨s g k, funext fun j => ?_⟩
  have e := congrArg (fun x : PT4.Abs.Ed d => x j) (h g y k)
  simp only [hg, Subsingleton.elim (g • y) y] at e
  rw [flipI_apply] at e
  have e : (if j = i then -(W y).1 k j else (W y).1 k j) = (W y).1 (s g k) j := e
  rw [← e]
  rcases eq_or_ne j i with rfl | q
  · rw [ite_eq_left rfl, flip_self]
  · rw [ite_eq_right q, flip_ne q]

/-- Theorem D in the dimension `d` WITHOUT the condition (1.1): the `PT4.Gf.GroupFaces d`, word for word, with the hypothesis `NoFix ρ S` deleted -/
def GroupFacesNoRef (d : ℕ) : Prop := ∀ (G : Type) [Group G] [Finite G] (ρ : G →* (PT4.Abs.Ed d ≃ₗᵢ[ℝ] PT4.Abs.Ed d)), Function.Injective ρ → ∀ (ν : Type) [Finite ν] (S : Set (ν → ℝ)) [MulAction G S], PT4.G.Basic S → S.Nonempty →
  (∀ g : G, PT4.Equi.BasicMap (S := S) fun y => ((g • y : S) : ν → ℝ)) →
  ∀ (J : Type) [Finite J] [MulAction G J], (∀ (h : G) (j : J), h • j = j → h = 1) → ∀ (I : J → Type) [∀ j, Finite (I j)] (r : J → ℕ) (g : ∀ j, I j → Fin (r j) → ℝ), (∀ j, r j < d) → (∀ j, IsPolytope (g j)) →
  ∀ (F : ∀ j, S → Real (g j)), (∀ j i a, PT4.G.Reg (Subtype.val : S → ν → ℝ) fun y => (F j y).1 i a) →
  ∀ (hI : ∀ (h : G) (j : J), I (h • j) = I j) (hr : ∀ (h : G) (j : J), r (h • j) = r j), (∀ h j i a, g (h • j) i a = g j (cast (hI h j) i) (Fin.cast (hr h j) a)) →
  (∀ h j y i a, (F (h • j) (h • y)).1 i a = (F j y).1 (cast (hI h j) i) (Fin.cast (hr h j) a)) → ∀ N : ℕ,
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin d → ℝ) (s : G ≃* PT4.Grp.combAut v) (Θ : Cls v ≃ₜ S) (e : ∀ j, I j → V), N < Fintype.card V ∧ IsPolytope v ∧
      (∀ (g : G) (w w' : Real v), (∀ a, w'.1 ((s g : Equiv.Perm V) a) = w.1 a) → Θ (cl w') = g • Θ (cl w)) ∧ PT4.Syd.Geo ρ S v (fun g => (s g : Equiv.Perm V)) Θ ∧
      PT4.G.Apart e ∧ (∀ h j i, e (h • j) i = (s h : Equiv.Perm V) (e j (cast (hI h j) i))) ∧ ∀ (w : Real v) j, PT4.G.FaceAs (F j (Θ (cl w))).1 w.1 (e j)

/-- SOURCE: "Condition (1.1) is needed." and "we ... "Let d ≥ 4, let G ⊂ O(d) be the group of all signed permutations of the coordinates, and let S be a point. We show that a polytope P with the properties in Theorem D for these data has at most 2^d vertices. So the theorem is false without (1.1), for every d ≥ 4."
HAND PROOF. Let `W` be the realization of Theorem D (ii) over the point. The group permutes its vertices, so each change of the sign of one coordinate does. The space of the classes is a point, so it is compact. By the form of Theorem E for the reflection `x_i ↦ -x_i`, exactly one vertex has `x_i > 0`, or the vertices with `x_i ≥ 0` form a facet `A`.
In the second case let `b + ⟨u, x⟩` be the form of `A`. A change of the sign of `x_j`, `j ≠ i`, keeps `A`, so `u_j x_j = 0` at the vertices of `A`; if `u_j ≠ 0`, all vertices would have `x_j = 0`, which is impossible for a polytope of dimension `d`. So `u_j = 0` for `j ≠ i`, `A` lies on `x_i = c`, and all vertices have `x_i = ± c`, `c ≠ 0`.
In the first case the vertex `a` with `a_i > 0` is fixed by the other changes of signs, so `a_j = 0` for `j ≠ i`. Then no other coordinate is in the second case. So all coordinates are in the first case or all are in the second. In the second case a vertex is given by the signs of its coordinates, so there are at most `2^d`. In the first case `0` is the midpoint of two vertices,
so it is no vertex, each vertex has a coordinate that is not `0`, and it is given by this coordinate and its sign: at most `2d ≤ 2^d`. So for `N = 2^d` there is no such polytope.
FIDELITY. the theorem says that it is false for every `d ≥ 4`, which is the printed claim. The witness is the printed one: `cubeGroup d`, the isometries that permute the vectors `± e_i`, `S` one point, no
marked face. `point_bound` is the bound `2^d` for each group that contains the changes of signs. Difference to the printed proof: it does not use that the reflections are conjugate, so permutations of the coordinates are not needed. The proof is uniform in `d`; it holds for `d ≥ 1`. Not said: that (1.1) is needed for each single group and each single `S`; the paper
does not claim this (its Question 2 asks for it). -/
theorem condition_needed {d : ℕ} (hd : 4 ≤ d) : ¬ GroupFacesNoRef d := fun H => by
  let S : Set (Empty → ℝ) := Set.univ
  let _ : MulAction (cubeGroup d) S := { smul := fun _ y => y, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  let _ : MulAction (cubeGroup d) Empty := { smul := fun _ j => j.elim, one_smul := fun j => j.elim, mul_smul := fun _ _ j => j.elim }
  have hS : PT4.G.Basic S := PT4.MirE.basic_pt
  haveI : Subsingleton S := ⟨fun a b => Subtype.ext (funext fun i => i.elim)⟩
  haveI : Nonempty S := ⟨⟨fun i => i.elim, trivial⟩⟩
  haveI : CompactSpace S := Finite.compactSpace
  obtain ⟨V, fV, v, s, Θ, -, c1, c2, -, c4, -⟩ := H (cubeGroup d) (cubeGroup d).subtype Subtype.val_injective Empty S hS ⟨fun i => i.elim, trivial⟩ (fun _ => PT4.Gf.idMap hS)
    Empty (fun _ j => j.elim) (fun _ => Empty) (fun _ => 0) (fun j => j.elim) (fun j => j.elim) (fun j => j.elim) (fun j => j.elim) (fun j => j.elim) (fun _ j => j.elim) (fun _ j => j.elim) (fun _ j => j.elim) (fun _ j => j.elim) (2 ^ d)
  exact absurd (point_bound (by omega) _ (fun i => ⟨⟨flipI i, flipI_mem i⟩, rfl⟩) c2 _ Θ c4) (not_le.2 c1)

end PL.N2.NoRef
