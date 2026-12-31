/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoPolygonsJoint.Host

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Theorem 20, the glue at the simple vertices, R10.
(1) `edge_facets`: let g be a vertex on exactly D + 1 facets and g' a vertex such that only g and g' are on all common facets. Then exactly one facet of g does not contain g'. There is such a facet f1 (else x_g' is a multiple of x_g). Move from x_g along the ray on which the other D facets of g stay tight and f1 becomes > 0; the point is a sum of vertices on these D facets, one of them is not on f1, so it is not g, and it is on all common facets, so it is g'. (2) `names`: so the corners, their facets, the edges (each one once, with an order of its ends) and the axes have the names `CombJ`. (3) The vectors and forms of X_y, divided by s = sum of all facet forms, are cones `RlzJ`; (P3) is `fk`.
(4) The frame of one corner makes s constant; it is regular over Q in y. (5) `fam_of_realJ`. At the end the frame is taken back.

Notes on the statements. `TopFam` is the hypothesis of the text: one table for all y, regular vertices and forms, (P1) D + 1 facets at each vertex of V_0, (P2) the edge graph on V_0 is connected and has an edge, (P3) for a vertex a not in V_0 the facets at a that contain a vertex of V_0 fix a. The set of the edges is read from the table (`Edg`). No bound on the number of edges at a vertex of V_0 is needed: there are at most D + 1. S is any non-empty basic set, closed or not. The conclusion `GlueOut` speaks of EVERY realization of the lattice of Q_y, not only of those near Q_y. No cited theorem, no table of cases.

=== STATEMENTS
* tr, glueThm, glueThm3 : Theorem 20, the glue at the simple vertices, R10.
-/

/-! # Two polygons joint: glue theorem

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PT4.Jc

export PT4.Pa (iv)

end PT4.Jc

open Module Matrix Filter Topology PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Jc

open PT4.Dm PT4.Fp

open PT4Fin (Eh hom)

open PT4.Pa (iv iv_mul mul_iv eqm eqm_apply eqm_symm)

open PT4.Fa (Reg.one Reg.zero Reg.dot Reg.inv Reg.iv)

/-! ## 1. The facets at an edge -/
theorem edge_facets {D : ℕ} {ι φ : Type} [Fintype ι] [Fintype φ] {x : ι → EV (D + 2)} {h : φ → EV (D + 2)} (P : Pol x h) {g g' : ι} (hc : Nat.card {f // h f ⬝ᵥ x g = 0} = D + 1) (ne : g ≠ g')
    (E : ∀ u, (∀ f, h f ⬝ᵥ x g = 0 → h f ⬝ᵥ x g' = 0 → h f ⬝ᵥ x u = 0) → u = g ∨ u = g') :
    ∃ f1, h f1 ⬝ᵥ x g = 0 ∧ h f1 ⬝ᵥ x g' ≠ 0 ∧ ∀ f, h f ⬝ᵥ x g = 0 → f ≠ f1 → h f ⬝ᵥ x g' = 0 := by
  classical
  obtain ⟨f1, a1, a2⟩ : ∃ f1, h f1 ⬝ᵥ x g = 0 ∧ h f1 ⬝ᵥ x g' ≠ 0 := by
    by_contra k; push Not at k
    obtain ⟨c, hc⟩ := P.kv g (x g') k
    exact ne (P.iv g g' c hc).symm
  refine ⟨f1, a1, a2, ?_⟩
  let T := (Finset.univ.filter fun f => h f ⬝ᵥ x g = 0).erase f1
  have cT : T.card = D := by
    rw [Finset.card_erase_of_mem (by simp [a1])]
    have : (Finset.univ.filter fun f => h f ⬝ᵥ x g = 0).card = D + 1 := by rw [← hc, Nat.card_eq_fintype_card, Fintype.card_subtype]
    omega
  have x0 : x g ≠ 0 := fun k => by obtain ⟨l, hl⟩ := P.pos; have := hl g; rw [k, dotProduct_zero] at this; exact lt_irrefl _ this
  obtain ⟨z, z1, z2⟩ := PT4.Dm.Prm.moreB h T (by omega) x0
  have hT : ∀ f, h f ⬝ᵥ x g = 0 → f ≠ f1 → h f ⬝ᵥ z = 0 := fun f k1 k2 => z1 f (by simp [T, k1, k2])
  have z3 : h f1 ⬝ᵥ z ≠ 0 := fun k => by
    obtain ⟨c, hc⟩ := P.kv g z fun f hf => by
      by_cases q : f = f1
      · rw [q]; exact k
      · exact hT f hf q
    exact z2 c hc
  let w := (h f1 ⬝ᵥ z)⁻¹ • z
  have w1 : h f1 ⬝ᵥ w = 1 := by rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ z3]
  have wT : ∀ f, h f ⬝ᵥ x g = 0 → f ≠ f1 → h f ⬝ᵥ w = 0 := fun f k1 k2 => by rw [dotProduct_smul, hT f k1 k2, smul_zero]
  obtain ⟨ε, ε0, he⟩ := PT4.Sm2.small (fun f => h f ⬝ᵥ x g) (fun f => h f ⬝ᵥ w) fun f => ⟨P.nn f g, fun k => by
    by_cases q : f = f1
    · rw [q, w1]; exact zero_le_one
    · exact (wT f k q).ge⟩
  have hv : ∀ f, h f ⬝ᵥ (x g + ε • w) = h f ⬝ᵥ x g + ε * (h f ⬝ᵥ w) := fun f => by rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
  obtain ⟨c, c0, hc'⟩ := P.comp (x g + ε • w) fun f => by rw [hv]; exact he f
  have val : ∀ f, h f ⬝ᵥ (x g + ε • w) = ∑ i, c i * (h f ⬝ᵥ x i) := fun f => by rw [hc', dotProduct_sum]; exact Finset.sum_congr rfl fun i _ => by rw [dotProduct_smul, smul_eq_mul]
  obtain ⟨i, hi⟩ : ∃ i, c i * (h f1 ⬝ᵥ x i) ≠ 0 := by
    by_contra k; push Not at k
    have := val f1
    rw [hv, a1, w1, Finset.sum_eq_zero fun i _ => k i] at this; linarith
  have ci : c i ≠ 0 := left_ne_zero_of_mul hi
  have ti : ∀ f, h f ⬝ᵥ x g = 0 → f ≠ f1 → h f ⬝ᵥ x i = 0 := fun f k1 k2 => by
    have := val f
    rw [hv, k1, wT f k1 k2, mul_zero, add_zero] at this
    exact (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (c0 i) (P.nn f i)).1 this.symm i (Finset.mem_univ i))).resolve_left ci
  have := E i fun f k1 k2 => ti f k1 fun q => a2 (by rw [← q]; exact k2)
  rcases this with rfl | rfl
  · exact absurd (by rw [a1, mul_zero]) hi
  · exact ti

/-! ## 2. The names -/
/-- the names from the table -/
theorem names {D : ℕ} {A G Φ : Type} [Fintype A] [Fintype G] [Fintype Φ] {Z : Φ → A ⊕ G → Prop} (h1 : ∀ g, Nat.card {f // Z f (.inr g)} = D + 1)
    (h2 : ∀ g g', Edg Z g g' → ∃ f1, Z f1 (.inr g) ∧ ¬ Z f1 (.inr g') ∧ ∀ f, Z f (.inr g) → f ≠ f1 → Z f (.inr g')) (h3 : ∀ u u', (∀ f, Z f u → Z f u') → u' = u)
    (h4 : ∀ g g', Relation.ReflTransGen (Edg Z) g g') (h5 : ∃ g g', Edg Z g g') :
    ∃ (L : Type) (_ : Fintype L) (J : G → Type) (_ : ∀ v, Fintype (J v)) (C : CombJ D G Φ L A J), Nonempty L ∧ (∀ v f, Z f (.inr v) ↔ ∃ m, C.Hv v m = f) ∧ ∀ f a, C.Zn f a ↔ Z f (.inl a) := by
  classical
  let o : G → ℕ := fun g => (Fintype.equivFin G g).1
  have oi : Function.Injective o := fun a b h => (Fintype.equivFin G).injective (Fin.ext h)
  have sw : ∀ {g g'}, Edg Z g g' → Edg Z g' g := fun h => ⟨h.1.symm, fun u hu => (h.2 u fun f a b => hu f b a).symm⟩
  let L : Type := {p : G × G // o p.1 < o p.2 ∧ Edg Z p.1 p.2}
  let En : ∀ v, Fin (D + 1) ≃ {f // Z f (.inr v)} := fun v => have := Finite.of_fintype {f // Z f (.inr v)}; (Finite.equivFinOfCardEq (h1 v)).symm
  let Hv : G → Fin (D + 1) → Φ := fun v m => (En v m).1
  have Hvi : ∀ v, Function.Injective (Hv v) := fun v m m' h => (En v).injective (Subtype.ext h)
  have HvZ : ∀ v m, Z (Hv v m) (.inr v) := fun v m => (En v m).2
  have HvS : ∀ v f, Z f (.inr v) ↔ ∃ m, Hv v m = f := fun v f => ⟨fun h => ⟨(En v).symm ⟨f, h⟩, by simp only [Hv, Equiv.apply_symm_apply]⟩, by rintro ⟨m, rfl⟩; exact HvZ v m⟩
  -- the axis of an edge at an end
  have axx : ∀ v w, ∃ a : Fin (D + 1), Edg Z v w → ¬ Z (Hv v a) (.inr w) ∧ ∀ m, m ≠ a → Z (Hv v m) (.inr w) := fun v w => by
    by_cases k : Edg Z v w
    · obtain ⟨f1, a1, a2, a3⟩ := h2 v w k
      obtain ⟨a, rfl⟩ := (HvS v f1).1 a1
      exact ⟨a, fun _ => ⟨a2, fun m hm => a3 _ (HvZ v m) fun q => hm (Hvi v q)⟩⟩
    · exact ⟨0, fun q => absurd q k⟩
  choose ax hax using axx
  let tri : L → Fin D → Φ := fun l i => Hv l.1.1 ((ax l.1.1 l.1.2).succAbove i)
  have tri0 : ∀ l i, Z (tri l i) (.inr l.1.1) := fun l i => HvZ _ _
  have tri1 : ∀ l i, Z (tri l i) (.inr l.1.2) := fun l i => (hax _ _ l.2.2).2 _ (Fin.succAbove_ne _ _)
  have triS : ∀ l f, Z f (.inr l.1.1) → Z f (.inr l.1.2) → ∃ i, tri l i = f := fun l f a b => by
    obtain ⟨m, rfl⟩ := (HvS _ _).1 a
    obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq (x := m) (y := ax l.1.1 l.1.2) fun q => (hax _ _ l.2.2).1 (by rw [← q]; exact b)
    exact ⟨i, by simp only [tri, hi]⟩
  have trii : ∀ l, Function.Injective (tri l) := fun l i i' h => Fin.succAbove_right_injective (Hvi _ h)
  let J : G → Type := fun v => {l : L // l.1.1 = v ∨ l.1.2 = v}
  let ot : ∀ v, J v → G := fun v l => if l.1.1.1 = v then l.1.1.2 else l.1.1.1
  have otE : ∀ v l, Edg Z v (ot v l) := fun v l => by
    simp only [ot]; split_ifs with q
    · have := l.1.2.2; rwa [q] at this
    · have := sw l.1.2.2; rwa [l.2.resolve_left q] at this
  have tv : ∀ v (l : J v) i, Z (tri l.1 i) (.inr v) := fun v l i => by
    rcases l.2 with q | q
    · have := tri0 l.1 i; rwa [q] at this
    · have := tri1 l.1 i; rwa [q] at this
  have tot : ∀ v (l : J v) i, Z (tri l.1 i) (.inr (ot v l)) := fun v l i => by simp only [ot]; split_ifs; exacts [tri1 l.1 i, tri0 l.1 i]
  choose q hq using fun v (l : J v) i => (HvS v (tri l.1 i)).1 (tv v l i)
  have only : ∀ (l : L) v, (∀ i, ∃ m, Hv v m = tri l i) → v = l.1.1 ∨ v = l.1.2 := fun l v h => by
    have := l.2.2.2 (.inr v) fun f a b => by obtain ⟨i, rfl⟩ := triS l f a b; exact (HvS _ _).2 (h i)
    simpa using this
  refine ⟨L, Fintype.ofFinite _, J, fun v => Fintype.ofFinite _,
    { Hv := Hv, e0 := fun l => l.1.1, e1 := fun l => l.1.2, tri := tri, ed := fun v l => l.1, ax := fun v l => ax v (ot v l), q := q, Zn := fun f a => Z f (.inl a)
      qt := hq, qp := fun v => ⟨fun l l' h => ?_, fun l i i' h => ?_, fun l i h => ?_⟩, ei := fun v => Subtype.val_injective, hv := Hvi
      at0 := fun l => ⟨⟨l, .inl rfl⟩, rfl⟩, at1 := fun l => ⟨⟨l, .inr rfl⟩, rfl⟩, only := only, inj := fun v w h => ?_, ne := fun l => l.2.2.1, bz := fun l b => ?_, bv := fun v b => ?_, fi := fun b b' h => ?_, con := fun v w => ?_ }, ?_, HvS, fun f a => Iff.rfl⟩
  · -- different edges at a corner have different axes
    have a1 := hax _ _ (otE v l); have a2 := hax _ _ (otE v l')
    have h : ax v (ot v l) = ax v (ot v l') := h
    have : ot v l' = ot v l := by
      have := (otE v l).2 (.inr (ot v l')) fun f b1 b2 => by
        obtain ⟨m, rfl⟩ := (HvS v f).1 b1
        exact a2.2 m fun k => a1.1 (by rw [h, ← k]; exact b2)
      rcases this with k | k
      · exact absurd (Sum.inr.inj k).symm (otE v l').1
      · exact Sum.inr.inj k
    apply Subtype.ext; apply Subtype.ext
    obtain ⟨⟨⟨a, b⟩, l1, l2⟩, l3⟩ := l
    obtain ⟨⟨⟨a', b'⟩, l1', l2'⟩, l3'⟩ := l'
    simp only [ot] at this l3 l3' l1 l1' ⊢
    split_ifs at this with k1 k2 k2
    · rw [k1, k2, this]
    · have e1 : a' = b := k1.trans (l3.resolve_left k2).symm
      rw [e1, this] at l1'; omega
    · have e1 : b' = a := (l3'.resolve_left k1).trans k2.symm
      rw [e1, this] at l1'; omega
    · rw [l3.resolve_left k2, l3'.resolve_left k1, this]
  · exact trii l.1 (by rw [← hq, ← hq, h])
  · exact (hax _ _ (otE v l)).1 (by have := tot v l i; rw [← hq, h] at this; exact this)
  · have := h3 (.inr v) (.inr w) fun f hf => by obtain ⟨m, rfl⟩ := (HvS v f).1 hf; exact (HvS _ _).2 (h m)
    exact (Sum.inr.inj this).symm
  · by_contra k; push Not at k
    have := l.2.2.2 (.inl b) fun f a c => by obtain ⟨i, rfl⟩ := triS l f a c; exact k i
    simp at this
  · by_contra k; push Not at k
    have := h3 (.inr v) (.inl b) fun f hf => by obtain ⟨m, rfl⟩ := (HvS v f).1 hf; exact k m
    simp at this
  · exact Sum.inl.inj (h3 _ _ h)
  · have st : ∀ a b, Edg Z a b → ∃ l : L, (a = l.1.1 ∧ b = l.1.2) ∨ (a = l.1.2 ∧ b = l.1.1) := fun a b hab => ?_
    · induction h4 v w with
      | refl => exact .refl
      | tail _ hab ih => exact ih.tail (st _ _ hab)
    rcases lt_trichotomy (o a) (o b) with k | k | k
    · exact ⟨⟨(a, b), k, hab⟩, .inl ⟨rfl, rfl⟩⟩
    · exact absurd (oi k) hab.1
    · exact ⟨⟨(b, a), k, sw hab⟩, .inr ⟨rfl, rfl⟩⟩
  · obtain ⟨a, b, hab⟩ := h5
    rcases lt_trichotomy (o a) (o b) with k | k | k
    · exact ⟨⟨(a, b), k, hab⟩⟩
    · exact absurd (oi k) hab.1
    · exact ⟨⟨(b, a), k, sw hab⟩⟩

/-! ## 3. A change of the frame -/
theorem iv_dot {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (t y : EV n) : (t ᵥ* iv M) ⬝ᵥ y = t ⬝ᵥ (iv M *ᵥ y) := (Matrix.dotProduct_mulVec _ _ _).symm

theorem iv_dot' {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.det ≠ 0) (t y : EV n) : (t ᵥ* iv M) ⬝ᵥ (M *ᵥ y) = t ⬝ᵥ y := by rw [iv_dot, Matrix.mulVec_mulVec, iv_mul hM, Matrix.one_mulVec]

section

variable {D : ℕ} {G N L B : Type} {J : G → Type} [Fintype G] [Fintype N] [Fintype L] [Fintype B] [∀ v, Fintype (J v)] {C : CombJ D G N L B J}

variable {H : N → EV (D + 2)} {s : EV (D + 2)} {u : G → EV (D + 2)} {f : B → EV (D + 2)}

theorem RlzJ.tr (R : RlzJ C H s u f) {M : Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ} (hM : M.det ≠ 0) : RlzJ C (fun n => H n ᵥ* iv M) (s ᵥ* iv M) (fun v => M *ᵥ u v) fun b => M *ᵥ f b := by
  have back : ∀ (y : EV (D + 2)) (c : ℝ) (z : EV (D + 2)), iv M *ᵥ y = c • z → y = c • (M *ᵥ z) := fun y c z h => by rw [← Matrix.mulVec_smul, ← h, Matrix.mulVec_mulVec, mul_iv hM, Matrix.one_mulVec]
  have bk2 : ∀ (t : EV (D + 2)) (c : ℝ) (z : EV (D + 2)), t = c • (z ᵥ* iv M) → t ᵥ* M = c • z := fun t c z h => by rw [h, Matrix.smul_vecMul, Matrix.vecMul_vecMul, iv_mul hM, Matrix.vecMul_one]
  refine ⟨fun n v => ?_, fun v y hy => ?_, fun v => ?_, fun n b => ?_, fun b => ?_, fun b y hy => ?_, fun n hn y hy => ?_, fun n n' c h => ?_, fun y hy => ?_⟩
  · rw [iv_dot' hM]; exact R.un n v
  · obtain ⟨c, hc⟩ := R.uk v (iv M *ᵥ y) fun m => by rw [← iv_dot]; exact hy m
    exact ⟨c, back _ _ _ hc⟩
  · rw [iv_dot' hM]; exact R.us v
  · rw [iv_dot' hM]; exact R.fn n b
  · rw [iv_dot' hM]; exact R.fs b
  · obtain ⟨c, hc⟩ := R.fk b (iv M *ᵥ y) fun n h1 h2 => by rw [← iv_dot]; exact hy n h1 h2
    exact ⟨c, back _ _ _ hc⟩
  · obtain ⟨c, hc⟩ := R.k0 n hn (y ᵥ* M) fun b hb => by rw [← Matrix.dotProduct_mulVec]; exact hy b hb
    refine ⟨c, ?_⟩
    rw [← Matrix.smul_vecMul, ← hc, Matrix.vecMul_vecMul, mul_iv hM, Matrix.vecMul_one]
  · refine R.jn n n' c ?_
    have := bk2 _ _ _ h
    rwa [Matrix.vecMul_vecMul, iv_mul hM, Matrix.vecMul_one] at this
  · obtain ⟨c, d, c0, d0, e⟩ := R.comp (iv M *ᵥ y) fun n => by rw [← iv_dot]; exact hy n
    refine ⟨c, d, c0, d0, ?_⟩
    have := congrArg (M *ᵥ ·) e
    simp only [Matrix.mulVec_mulVec, mul_iv hM, Matrix.one_mulVec, Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_smul] at this
    exact this

end

/-! ## 4. Theorem 20 -/
/-- R10: THE GLUE AT THE SIMPLE VERTICES -/
theorem glueThm {D : ℕ} (hD : 2 ≤ D) (GT : GoodTables D) : GlueThm D := by
  classical
  intro σ _ E H hne A G Φ _ _ _ x l Z TF M
  let y0 : Basic E H := ⟨_, hne.some_mem⟩
  have P := TF.pol
  obtain ⟨L, _, J, _, C, neL, CH, CZ⟩ := names (D := D) (Z := Z) TF.P1 (fun g g' hg => by
      obtain ⟨f1, a1, a2, a3⟩ := edge_facets (P y0) (g := .inr g) (g' := .inr g') (by simp only [TF.tab]; exact TF.P1 g) (fun k => hg.1 (Sum.inr.inj k)) (by simp only [TF.tab]; exact hg.2)
      simp only [TF.tab, ne_eq] at a1 a2 a3
      exact ⟨f1, a1, a2, a3⟩)
    (fun u u' h => by
      obtain ⟨c, hc⟩ := (P y0).kv u (x y0 u') fun f hf => by rw [TF.tab] at hf ⊢; exact h f hf
      exact (P y0).iv u u' c hc) TF.P2.1 TF.P2.2
  -- the sum of the forms
  let s : Basic E H → EV (D + 2) := fun y => ∑ f, l y f
  have sv : ∀ y z, s y ⬝ᵥ z = ∑ f, l y f ⬝ᵥ z := fun y z => sum_dotProduct _ _ _
  have sp : ∀ y v, 0 < s y ⬝ᵥ x y v := fun y v => by
    obtain ⟨f, hf⟩ := (P y).dc.zx v
    rw [sv]; exact Finset.sum_pos' (fun f _ => (P y).nn f v) ⟨f, Finset.mem_univ f, lt_of_le_of_ne ((P y).nn f v) hf.symm⟩
  let X : Basic E H → A ⊕ G → EV (D + 2) := fun y v => (s y ⬝ᵥ x y v)⁻¹ • x y v
  have Xv : ∀ y t v, t ⬝ᵥ X y v = (s y ⬝ᵥ x y v)⁻¹ * (t ⬝ᵥ x y v) := fun y t v => by rw [dotProduct_smul, smul_eq_mul]
  have Xn : ∀ y f v, 0 ≤ l y f ⬝ᵥ X y v ∧ (l y f ⬝ᵥ X y v = 0 ↔ Z f v) := fun y f v => by
    rw [Xv]; exact ⟨mul_nonneg (inv_pos.2 (sp y v)).le ((P y).nn f v), by rw [mul_eq_zero, or_iff_right (inv_pos.2 (sp y v)).ne', TF.tab]⟩
  have Xk : ∀ y v z (c : ℝ), z = c • x y v → z = (c * (s y ⬝ᵥ x y v)) • X y v := fun y v z c h => by rw [h, smul_smul, mul_assoc, mul_inv_cancel₀ (sp y v).ne', mul_one]
  have Xs : ∀ y v, s y ⬝ᵥ X y v = 1 := fun y v => by rw [Xv, inv_mul_cancel₀ (sp y v).ne']
  have R0 : ∀ y, RlzJ C (l y) (s y) (fun v => X y (.inr v)) fun a => X y (.inl a) := fun y => by
    refine ⟨fun n v => ⟨(Xn y n _).1, (Xn y n _).2.trans (CH v n)⟩, fun v z hz => ?_, fun v => Xs y _, fun n a => ⟨(Xn y n _).1, (Xn y n _).2.trans (CZ n a).symm⟩, fun a => Xs y _, fun a z hz => ?_, fun n hn z hz => ?_, (P y).jf, fun z hz => ?_⟩
    · obtain ⟨c, hc⟩ := (P y).kv (.inr v) z fun f hf => by rw [TF.tab, CH] at hf; obtain ⟨m, rfl⟩ := hf; exact hz m
      exact ⟨_, Xk _ _ _ _ hc⟩
    · obtain ⟨c, hc⟩ := TF.P3 y a z fun f h1 ⟨g, h2⟩ => hz f ((CZ f a).2 h1) (by obtain ⟨m, hm⟩ := (CH g f).1 h2; exact ⟨g, m, hm⟩)
      exact ⟨_, Xk _ _ _ _ hc⟩
    · refine (P y).kf n z fun v hv => ?_
      rw [TF.tab] at hv
      rcases v with a | v
      · have := hz a ((CZ n a).2 hv)
        rw [Xv] at this; exact (mul_eq_zero.1 this).resolve_left (inv_pos.2 (sp y _)).ne'
      · obtain ⟨m, hm⟩ := (CH v n).1 hv; exact absurd hm (hn v m)
    · obtain ⟨c, c0, hc⟩ := (P y).comp z hz
      refine ⟨fun v => c (.inr v) * (s y ⬝ᵥ x y (.inr v)), fun a => c (.inl a) * (s y ⬝ᵥ x y (.inl a)), fun v => mul_nonneg (c0 _) (sp y _).le, fun a => mul_nonneg (c0 _) (sp y _).le, ?_⟩
      refine hc.trans ?_
      rw [Fintype.sum_sum_type]
      refine (add_comm _ _).trans ?_
      exact congrArg₂ _ (Finset.sum_congr rfl fun v _ => Xk y _ _ _ rfl) (Finset.sum_congr rfl fun a _ => Xk y _ _ _ rfl)
  -- the frame of one corner
  let v0 : G := C.e0 (Classical.arbitrary L)
  let W : Basic E H → Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ := fun y => Md C (l y) (s y) v0 1
  have Wd : ∀ y, (W y).det ≠ 0 := fun y => (R0 y).Md_det v0 one_ne_zero
  have sr : ∀ a, Reg E H fun y => s y a := fun a => by simp only [s, Finset.sum_apply]; exact Reg.sum _ fun f => TF.lr f a
  have Wr : ∀ i j, Reg E H fun y => W y i j := fun i j => Md_reg (C := C) (H := l) (s := s) TF.lr sr Reg.one (fun _ => one_pos) v0 i j
  have tr : ∀ {t : Basic E H → EV (D + 2)}, (∀ a, Reg E H fun y => t y a) → ∀ a, Reg E H fun y => (t y ᵥ* iv (W y)) a := fun h a => Reg.dot h fun j => Reg.iv Wr Wd j a
  have tu : ∀ {t : Basic E H → EV (D + 2)}, (∀ a, Reg E H fun y => t y a) → ∀ a, Reg E H fun y => (W y *ᵥ t y) a := fun h a => Reg.dot (fun j => Wr a j) h
  have Xr : ∀ v a, Reg E H fun y => X y v a := fun v a => (Reg.inv (Reg.dot sr (TF.xr v)) fun y => (sp y v).ne').mul (TF.xr v a)
  have sc : ∀ y, s y ᵥ* iv (W y) = Pi.single (Fin.last (D + 1)) 1 := fun y => by
    funext i
    have h1 := Md_4 (C := C) (H := l y) (s := s y) v0 1 (iv (W y) *ᵥ Pi.single i 1)
    rw [show Md C (l y) (s y) v0 1 = W y from rfl, Matrix.mulVec_mulVec, mul_iv (Wd y), Matrix.one_mulVec, ← iv_dot, dotProduct_single, mul_one] at h1
    rw [← h1]; simp only [Pi.single_apply, eq_comm]
  obtain ⟨V, iV, Q, e, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := fam_of_realJ hD GT hne (fun y => (R0 y).tr (Wd y)) (fun n => tr (TF.lr n)) (tr sr) (fun v => tu (Xr _)) (fun b => tu (Xr _)) M fun y y' => by rw [sc, sc]
  refine ⟨V, iV, Q, e, a1, a2, a3, a4, a5, a6, fun y κ w σ' hw => ?_, fun ρ hρ => a8 ρ (fun b hb => ?_) fun v => ?_, a9, a10, a11⟩
  · obtain ⟨T, c, h1, h2⟩ := a7 y κ w σ' hw
    refine ⟨T.trans (eqm (Wd y)).symm, fun a => c a * (s y ⬝ᵥ x y (.inl a))⁻¹, fun a => ⟨mul_pos (h1 a).1 (inv_pos.2 (sp y _)), ?_⟩, fun n v => ?_⟩
    · rw [LinearEquiv.trans_apply, (h1 a).2, map_smul, mul_smul]
      congr 1
      rw [LinearEquiv.symm_apply_eq, eqm_apply]
    · have := h2 n v
      rw [iv_dot] at this
      rw [LinearEquiv.trans_apply, eqm_symm]; exact this
  · obtain ⟨a, ha, q⟩ := hρ (.inl b) fun f hf => (CZ f b).1 (hb f fun a ha => (CZ f a).2 (hf a ha))
    obtain rfl := Sum.inl.inj q; exact ha
  · by_contra k; push Not at k
    obtain ⟨a, -, q⟩ := hρ (.inr v) fun f hf => (CH v f).2 (k f fun a ha => (CZ f a).2 (hf a ha))
    exact Sum.inl_ne_inr q

/-- R10 FOR 4-POLYTOPES, with no hypothesis -/
theorem glueThm3 : GlueThm 3 := glueThm (by norm_num) goodTables3

end PT4.Jc
