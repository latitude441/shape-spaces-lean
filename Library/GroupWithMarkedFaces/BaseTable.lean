/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.GroupWithMarkedFaces.Base
public import Library.GroupWithMarkedFaces.StarSum
public import Library.GroupWithMarkedFaces.AssemblyForm

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: a part of the proof of Lemma 3.2. Written from the Lean proof.

(1) The table is defined by cases. A facet of the coloured polytope contains a vertex of the block at (g, q0) exactly if it is the facet with some colour j there and the vertex is on the form j of the block. A facet of a block contains vertices of this block only. (2) At an old corner the facets are the D + 1 old ones. At a corner of a block they are those of the block, where the form j is read as the facet of colour j. So the number is D + 1. (3) For an edge of the coloured polytope in the direction i, the block at an end (g, q0) has exactly one vertex on all forms but i, and it is special. So the edge goes on to this vertex. (4) The graph is connected: the blocks without the corner that is glued are connected, and each edge of the connected graph of the coloured polytope lifts. (5) G moves the names of the corners from the left and keeps the colours, so it acts on the table. A facet of a block is in one block only, and two facets of one colour at one corner are equal.

=== STATEMENTS
* tz_card : In the table of the coloured polytope with blocks each special corner is on exactly D + 1 facets.
* tz_con : In this table the graph of the special corners is connected.
* tz_act : G acts on this table, and two facets of one orbit at one special corner are equal.
-/

/-! # Group with marked faces: base table

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Gf

export PT4.Pa (iv)

open PT4.Dm PT4.Fp PT4.Jc PT4.Dd PT4.Dma PT4.Syd

open PT4.Pa (iv_mul mul_iv)

open PT4.Fa (Reg.one Reg.zero Reg.dot Reg.inv Reg.iv)

theorem c_in {D : ℕ} {N C : Type} (X : SCmb D N C) (v) : Function.Injective (X.c v) := fun i j h => by rw [← X.lc v i, h, X.lc]

/-- the corners that stay and the new corners -/
abbrev Qn (Q : Type) (q0 : Q) (G0 : Type) : Type := {q : Q // q ≠ q0} ⊕ G0

section

variable {D : ℕ} {N G Q K A G0 : Type} [Group G] [MulAction G N] (X : SCmb D N (G × Q)) (q0 : Q) (W : Fin (D + 1) ⊕ K → A ⊕ G0 → Prop)

/-- the vertex w of the block at the corner g -/
def bl (g : G) : A ⊕ G0 → Orb G A ⊕ (G × Qn Q q0 G0) := Sum.elim (fun a => .inl (g, a)) fun γ => .inr (g, .inr γ)

/-- the table of the coloured polytope with a block at each corner of the orbit q0 -/
def tZ : N ⊕ Orb G K → Orb G A ⊕ (G × Qn Q q0 G0) → Prop
  | .inl n, .inl p => ∃ j, X.c (p.1, q0) j = n ∧ W (.inl j) (.inl p.2)
  | .inl n, .inr (g, .inl q) => ∃ j, X.c (g, q.1) j = n
  | .inl n, .inr (g, .inr γ) => ∃ j, X.c (g, q0) j = n ∧ W (.inl j) (.inr γ)
  | .inr p, .inl p' => p'.1 = p.1 ∧ W (.inr p.2) (.inl p'.2)
  | .inr _, .inr (_, .inl _) => False
  | .inr p, .inr (g, .inr γ) => g = p.1 ∧ W (.inr p.2) (.inr γ)

/-- the corner of the coloured polytope at which a vertex lies -/
def cor : Orb G A ⊕ (G × Qn Q q0 G0) → G × Q
  | .inl p => (p.1, q0)
  | .inr (g, .inl q) => (g, q.1)
  | .inr (g, .inr _) => (g, q0)

theorem bl_or (u : Orb G A ⊕ (G × Qn Q q0 G0)) : (∃ g w, u = bl q0 g w) ∨ ∃ g q, u = .inr (g, .inl q) := by
  rcases u with ⟨g, a⟩ | ⟨g, q | γ⟩
  exacts [.inl ⟨g, .inl a, rfl⟩, .inr ⟨g, q, rfl⟩, .inl ⟨g, .inr γ, rfl⟩]

theorem cor_bl (g : G) (w : A ⊕ G0) : cor q0 (bl q0 g w) = (g, q0) := by rcases w with a | γ <;> rfl

theorem tz_l (n : N) (g : G) (w : A ⊕ G0) : tZ X q0 W (.inl n) (bl q0 g w) ↔ ∃ j, X.c (g, q0) j = n ∧ W (.inl j) w := by rcases w with a | γ <;> exact Iff.rfl

theorem tz_r (p : Orb G K) (g : G) (w : A ⊕ G0) : tZ X q0 W (.inr p) (bl q0 g w) ↔ g = p.1 ∧ W (.inr p.2) w := by rcases w with a | γ <;> exact Iff.rfl

theorem tz_c (g : G) (j) (w : A ⊕ G0) : tZ X q0 W (.inl (X.c (g, q0) j)) (bl q0 g w) ↔ W (.inl j) w :=
  (tz_l X q0 W _ g w).trans ⟨fun ⟨j', h, k⟩ => by rwa [c_in X _ h] at k, fun h => ⟨j, rfl, h⟩⟩

theorem tz_cor {n : N} {u} (h : tZ X q0 W (.inl n) u) : ∃ j, X.c (cor q0 u) j = n := by
  rcases bl_or q0 u with ⟨g, w, rfl⟩ | ⟨g, q, rfl⟩
  · obtain ⟨j, h, -⟩ := (tz_l X q0 W n g w).1 h; exact ⟨j, by rw [cor_bl]; exact h⟩
  · exact h

variable (γ : Fin (D + 1) → G0)

open Classical in
/-- the vertex over the corner v on the edge in the direction i -/
noncomputable def ln (v : G × Q) (i : Fin (D + 1)) : G × Qn Q q0 G0 := if h : v.2 = q0 then (v.1, .inr (γ i)) else (v.1, .inl ⟨v.2, h⟩)

theorem ln_o (g : G) (i) : ln q0 γ (g, q0) i = (g, .inr (γ i)) := dif_pos rfl

theorem ln_n (g : G) (q : {q // q ≠ q0}) (i) : ln q0 γ (g, q.1) i = (g, .inl q) := dif_neg q.2

theorem v_or (v : G × Q) : (∃ g, v = (g, q0)) ∨ ∃ (g : G) (q : {q // q ≠ q0}), v = (g, q.1) := by
  by_cases h : v.2 = q0
  · exact .inl ⟨v.1, Prod.ext rfl h⟩
  · exact .inr ⟨v.1, ⟨v.2, h⟩, rfl⟩

theorem cor_ln (v : G × Q) (i) : cor q0 (.inr (ln q0 γ v i) : Orb G A ⊕ (G × Qn Q q0 G0)) = v := by
  rcases v_or q0 v with ⟨g, rfl⟩ | ⟨g, q, rfl⟩
  · rw [ln_o]; rfl
  · rw [ln_n]; rfl

variable (g1 : ∀ m m', W (.inl m') (.inr (γ m)) ↔ m' ≠ m) (g2 : ∀ m u, (∀ m', m' ≠ m → W (.inl m') u) → u = .inr (γ m))

include g1 in
theorem ln_c (v : G × Q) {i j} (h : j ≠ i) : tZ X q0 W (.inl (X.c v j)) (.inr (ln q0 γ v i)) := by
  rcases v_or q0 v with ⟨g, rfl⟩ | ⟨g, q, rfl⟩
  · rw [ln_o]; exact ⟨j, rfl, (g1 i j).2 h⟩
  · rw [ln_n]; exact ⟨j, rfl⟩

include g2 in
theorem ln_u (u) (i) (h : ∀ j, j ≠ i → tZ X q0 W (.inl (X.c (cor q0 u) j)) u) : u = .inr (ln q0 γ (cor q0 u) i) := by
  rcases bl_or q0 u with ⟨g, w, rfl⟩ | ⟨g, q, rfl⟩
  · rw [cor_bl] at h ⊢
    rw [ln_o, g2 i w fun m hm => (tz_c X q0 W g m w).1 (h m hm)]; rfl
  · show _ = Sum.inr (ln q0 γ (g, q.1) i); rw [ln_n]

include g1 g2 in
/-- each edge of the coloured polytope stays an edge -/
theorem ln_edg (v : G × Q) (i) : Edg (tZ X q0 W) (ln q0 γ v i) (ln q0 γ (X.fl v i) i) := by
  refine ⟨fun h => X.fne v i ?_, fun u hu => ?_⟩
  · have := congrArg (fun a => cor q0 (.inr a : Orb G A ⊕ (G × Qn Q q0 G0))) h
    simp only [cor_ln] at this; exact this.symm
  · have k : ∀ j, j ≠ i → tZ X q0 W (.inl (X.c v j)) u := fun j hj => hu _ (ln_c X q0 W γ g1 v hj) (by rw [← X.f1 v i j hj]; exact ln_c X q0 W γ g1 _ hj)
    have k2 : ∀ j, j ≠ i → X.c (cor q0 u) j = X.c v j := fun j hj => by
      obtain ⟨j', h⟩ := tz_cor X q0 W (k j hj); have e := X.lj h; subst e; exact h
    have e := ln_u X q0 W γ g2 u i fun j hj => by rw [k2 j hj]; exact k j hj
    rcases X.f3 v (cor q0 u) i k2 with h | h
    · left; rw [h] at e; exact e
    · right; rw [h] at e; exact e

/-- the edges of the block stay edges -/
theorem bl_edg (g : G) {a b : G0} (h : Eg W a b) : Edg (tZ X q0 W) (g, .inr a) (g, .inr b) := by
  obtain ⟨h1, h2, k, k1, k2⟩ := h
  refine ⟨fun h => h1 (Sum.inr.inj (congrArg Prod.snd h)), fun u hu => ?_⟩
  have e := hu (.inr (g, k)) ⟨rfl, k1⟩ ⟨rfl, k2⟩
  rcases bl_or q0 u with ⟨g', w, rfl⟩ | ⟨g', q, rfl⟩
  · obtain rfl : g' = g := ((tz_r X q0 W _ _ _).1 e).1
    have : w = .inr a ∨ w = .inr b := h2 w fun f f1 f2 => by
      rcases f with j | k
      · exact (tz_c X q0 W g' j w).1 (hu (.inl (X.c (g', q0) j)) ⟨j, rfl, f1⟩ ⟨j, rfl, f2⟩)
      · exact ((tz_r X q0 W (g', k) g' w).1 (hu (.inr (g', k)) ⟨rfl, f1⟩ ⟨rfl, f2⟩)).2
    rcases this with rfl | rfl
    exacts [.inl rfl, .inr rfl]
  · exact e.elim

include g1 g2 in
theorem tz_con (con : ∀ a b, Relation.ReflTransGen (Eg W) a b) (u u' : G × Qn Q q0 G0) : Relation.ReflTransGen (Edg (tZ X q0 W)) u u' := by
  have same : ∀ u u' : G × Qn Q q0 G0, cor q0 (.inr u : Orb G A ⊕ (G × Qn Q q0 G0)) = cor q0 (.inr u' : Orb G A ⊕ (G × Qn Q q0 G0)) → Relation.ReflTransGen (Edg (tZ X q0 W)) u u' := by
    rintro ⟨g, q | a⟩ ⟨g', q' | b⟩ h
    · have h : (g, q.1) = (g', q'.1) := h
      rw [show g = g' from congrArg Prod.fst h, show q = q' from Subtype.ext (congrArg Prod.snd h)]
    · have h : (g, q.1) = (g', q0) := h
      exact absurd (congrArg Prod.snd h) q.2
    · have h : (g, q0) = (g', q'.1) := h
      exact absurd (congrArg Prod.snd h).symm q'.2
    · have h : (g, q0) = (g', q0) := h
      rw [show g = g' from congrArg Prod.fst h]
      exact Relation.ReflTransGen.lift (fun a : G0 => ((g', .inr a) : G × Qn Q q0 G0)) (fun _ _ h => bl_edg X q0 W g' h) _ _ (con a b)
  have key : ∀ v w, Relation.ReflTransGen (fun v w => ∃ i, w = X.fl v i) v w → ∀ u u' : G × Qn Q q0 G0, cor q0 (.inr u : Orb G A ⊕ (G × Qn Q q0 G0)) = v → cor q0 (.inr u' : Orb G A ⊕ (G × Qn Q q0 G0)) = w → Relation.ReflTransGen (Edg (tZ X q0 W)) u u' := fun v w h => by
    induction h with
    | refl => exact fun u u' h h' => same u u' (h.trans h'.symm)
    | tail _ hs ih =>
      obtain ⟨i, rfl⟩ := hs
      exact fun u u' h h' => ((ih u _ h (cor_ln q0 γ _ i)).tail (ln_edg X q0 W γ g1 g2 _ i)).trans (same _ _ ((cor_ln q0 γ _ i).trans h'.symm))
  exact key _ _ (X.con _ _) u u' rfl rfl

/-- each new corner is on D + 1 facets -/
theorem tz_card (P1 : ∀ a, Nat.card {f // W f (.inr a)} = D + 1) (u : G × Qn Q q0 G0) : Nat.card {f // tZ X q0 W f (.inr u)} = D + 1 := by
  obtain ⟨g, q | a⟩ := u
  · have e : Fin (D + 1) ≃ {f // tZ X q0 W f (.inr (g, .inl q))} := Equiv.ofBijective (fun j => ⟨.inl (X.c (g, q.1) j), j, rfl⟩) ⟨fun j j' h => c_in X _ (Sum.inl.inj (congrArg Subtype.val h)), by
      rintro ⟨n | p, h⟩
      · obtain ⟨j, rfl⟩ := h; exact ⟨j, rfl⟩
      · exact h.elim⟩
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]
  · rw [← P1 a]
    refine (Nat.card_congr (Equiv.ofBijective (fun f : {f // W f (.inr a)} => (⟨Sum.map (X.c (g, q0)) (fun k => (g, k)) f.1, by
      obtain ⟨j | k, h⟩ := f
      exacts [⟨j, rfl, h⟩, ⟨rfl, h⟩]⟩ : {f // tZ X q0 W f (.inr (g, .inr a))})) ⟨fun f f' h => Subtype.ext ?_, ?_⟩)).symm
    · exact Sum.map_injective.2 ⟨c_in X _, fun k k' h => congrArg Prod.snd h⟩ (congrArg Subtype.val h)
    · rintro ⟨n | ⟨g', k⟩, h⟩
      · obtain ⟨j, rfl, h⟩ := h; exact ⟨⟨.inl j, h⟩, rfl⟩
      · obtain ⟨h1, h2⟩ := h; have h1 : g = g' := h1; subst h1; exact ⟨⟨.inr k, h2⟩, rfl⟩

/-- the group acts on the table -/
theorem tz_act (cc : ∀ g v i, X.c (sh g v) i = g • X.c v i) : GAct (tZ X q0 W : N ⊕ Orb G K → Orb G A ⊕ (G × Qn Q q0 G0) → Prop) := by
  have ci : ∀ (h g : G) q j n, X.c (h * g, q) j = h • n ↔ X.c (g, q) j = n := fun h g q j n => by
    rw [show X.c (h * g, q) j = h • X.c (g, q) j from cc h (g, q) j, smul_left_cancel_iff]
  constructor
  · rintro h (n | ⟨g', k⟩) (⟨g, a⟩ | ⟨g, q | a⟩)
    · exact exists_congr fun j => and_congr_left' (ci h g q0 j n)
    · exact exists_congr fun j => ci h g q.1 j n
    · exact exists_congr fun j => and_congr_left' (ci h g q0 j n)
    · exact and_congr_left' (mul_right_inj h)
    · exact Iff.rfl
    · exact and_congr_left' (mul_right_inj h)
  · have lb : ∀ (h : G) (v w : G × Q) i j n, X.c v i = n → X.c w j = h • n → i = j := fun h v w i j n h1 h2 => by
      rw [← h1, ← cc] at h2; exact (X.lj h2).symm
    rintro h (n | ⟨g', k⟩) ⟨g, q | a⟩ h1 h2
    · obtain ⟨j, e⟩ := h1; obtain ⟨j', e'⟩ := h2
      have := lb h _ _ _ _ _ e e'; subst this
      exact congrArg Sum.inl (e'.symm.trans e)
    · obtain ⟨j, e, -⟩ := h1; obtain ⟨j', e', -⟩ := h2
      have := lb h _ _ _ _ _ e e'; subst this
      exact congrArg Sum.inl (e'.symm.trans e)
    · exact h1.elim
    · have e1 : g = g' := h1.1
      have e2 : g = h * g' := h2.1
      exact congrArg Sum.inr (Prod.ext (e2.symm.trans e1) rfl)

end

end PT4.Gf
