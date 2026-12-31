/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.MarkedFacesJoint.EdgeCuts

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
`facetJoin : FacetJoin`. Let S be a non-empty basic set (closed or not) and X_y, y in S, a family of 4-polytopes with one table Z, with regular vertices x_a(y) and regular facet forms l_F(y). Let Mk be a set of facets, no two with a common vertex. Then there are a 4-polytope type J with regular members Q_y and an injective map e of the vertices of the marked facets to the vertices of J with: each face of a marked facet (the facet too) goes to a face of Q_y; the class space of J is homeomorphic to S by a biregular map Theta; in EVERY realization w of J, with y = Theta(class of w), one linear bijection takes all marked vertices of w to positive multiples of the vectors x_a(y): together the marked facets have the joint class of X_y.

One polytope for a family with disjoint marked facets.
(1) Stack. Take the polar of X_y: its vertices are the facets F of X_y, and no two marked ones are in a common facet of the polar. Cut its unmarked vertices and its edges with two unmarked ends (`trE_pol`), and take the polar again: this is X1_y. Its vertices are: w_G for each unmarked facet G, w_R for each ridge R between two unmarked facets, and all vertices a of X_y. Its facets are: the marked facets F; the pyramids over F meet G with the apex w_G; the simplices of the flags (G, R, edge).
(2) Mark the vertices of X1_y that are on the marked facets of X_y. Each facet of X1_y but the marked F contains some w_G, which is not marked. A marked vertex a is in some unmarked facet G and in a simplex with w_G, so {w_G, a} is an edge: this is (G2). (G1): two unmarked facets G, G' are connected in the polar without a marked facet (`conn_off`: linear programming, no Alexander duality); each step G, G1 gives the path w_G, w_R, w_G1 in X1_y; every other unmarked vertex is in a simplex with some w_G.
(3) `trF_top` cuts X1_y to a family with (P1), (P2), (P3), and the glue (`glueThm3`) gives J.
(4) Faces: let rho be a face of the marked facet F, a in F not in rho. By one step of linear programming in the polar there is a facet G with rho in G, a not in G, such that F and G have a common ridge; the pyramid over it contains rho and not a. So rho stays a face.

Notes on the statements. No cited theorem.

=== STATEMENTS
* facetJoin : One polytope for a family with disjoint marked facets. `facetJoin : FacetJoin`. Let S be a non-empty basic set (closed or not) and X_y, y in S, a family of 4-polytopes with one table Z, with regular vertices x_a(y) and regular facet forms l_F(y). Let Mk be a set of facets, no two with a common vertex. Then there are a 4-polytope type J with regular members Q_y and an injective map e of the vertices of the marked facets to the vertices of J with: each face of a marked facet (the facet too) goes to a face of Q_y; the class space of J is homeomorphic to S by a biregular map Theta; in EVERY realization w of J, with y = Theta(class of w), one linear bijection takes all marked vertices of w to positive multiples of the vectors x_a(y): together the marked facets have the joint class of X_y.
* clo_simp : a facet with four vertices: each two of them are an edge
-/

/-! # Marked faces joint: one polytope

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Jc

open PT4.Dm PT4.Fp PT4.Fa

open PT4Fin (Eh hom)

theorem pol_ne {V Φ : Type} [Fintype V] [Fintype Φ] {x : V → EV 5} {l : Φ → EV 5} (P : Pol x l) : Nonempty V := by
  by_contra k; rw [not_nonempty_iff] at k
  obtain ⟨c, -, h⟩ := P.comp (Pi.single 0 1) fun f => by obtain ⟨i, -⟩ := P.nz f; exact (k.false i).elim
  rw [Finset.univ_eq_empty, Finset.sum_empty] at h
  simpa using congrFun h 0

/-- another list of the vertices -/
theorem Pol.vre {V V' Φ : Type} [Fintype V] [Fintype V'] [Fintype Φ] {x : V → EV 5} {l : Φ → EV 5} (P : Pol x l) (e : V' ≃ V) : Pol (fun v => x (e v)) l where
  nn f i := P.nn f _
  pos := by obtain ⟨p, h⟩ := P.pos; exact ⟨p, fun i => h _⟩
  nz f := by obtain ⟨i, h⟩ := P.nz f; exact ⟨e.symm i, by rw [e.apply_symm_apply]; exact h⟩
  kv i y h := P.kv _ y h
  kf f y h := P.kf f y fun i hi => by have := h (e.symm i); rw [e.apply_symm_apply] at this; exact this hi
  iv i j c h := e.injective (P.iv _ _ c h)
  jf := P.jf
  comp y h := by
    obtain ⟨c, c0, hc⟩ := P.comp y h
    exact ⟨fun i => c (e i), fun i => c0 _, by rw [hc]; exact (Equiv.sum_comp e fun i => c i • x i).symm⟩

section

variable {A Φ : Type} (Z : Φ → A → Prop) (Mk : Set Φ)

/-- the names of the facets -/
def nm : {F // F ∈ Mk} ⊕ {F // F ∉ Mk} → Φ := Sum.elim Subtype.val Subtype.val

/-- the table of the polar -/
def Zd (a : A) (v : {F // F ∈ Mk} ⊕ {F // F ∉ Mk}) : Prop := Z (nm Mk v) a

/-- the vertices of the stacked polytope -/
abbrev IX : Type := {F // F ∉ Mk} ⊕ (E2 (Zd Z Mk) ⊕ A)

/-- its facets -/
abbrev JX : Type := {F // F ∈ Mk} ⊕ (E1 (Zd Z Mk) ⊕ G3 (Zd Z Mk))

/-- its table -/
def ZI (j : JX Z Mk) (i : IX Z Mk) : Prop := Z3 (Zd Z Mk) i j

/-- the marked vertices -/
def mkd (i : IX Z Mk) : Prop := ∃ a, i = .inr (.inr a) ∧ ∃ F ∈ Mk, Z F a

/-- edges between unmarked vertices -/
def adj (i i' : IX Z Mk) : Prop := i ≠ i' ∧ Clo (ZI Z Mk) {i, i'} ∧ ¬ mkd Z Mk i ∧ ¬ mkd Z Mk i'

end

section

variable {A Φ : Type} [Fintype A] [Fintype Φ] {Z : Φ → A → Prop} {Mk : Set Φ}

noncomputable instance iM : Fintype {F // F ∈ Mk} := Fintype.ofFinite _

noncomputable instance iW : Fintype {F // F ∉ Mk} := Fintype.ofFinite _

theorem adj.symm {i i' : IX Z Mk} (h : adj Z Mk i i') : adj Z Mk i' i := ⟨h.1.symm, by rw [Set.pair_comm]; exact h.2.1, h.2.2.2, h.2.2.1⟩

theorem mk1 (G : {F // F ∉ Mk}) : ¬ mkd Z Mk (.inl G) := by rintro ⟨a, h, -⟩; cases h

theorem mk2 (e : E2 (Zd Z Mk)) : ¬ mkd Z Mk (.inr (.inl e)) := by rintro ⟨a, h, -⟩; cases h

/-- a facet with four vertices: each two of them are an edge -/
theorem clo_simp {V Ψ : Type} [Fintype V] [Fintype Ψ] {x : V → EV 5} {l : Ψ → EV 5} (P : Pol x l) {F : Ψ} (h : Set.ncard {v | l F ⬝ᵥ x v = 0} = 4) {i j : V} (hi : l F ⬝ᵥ x i = 0) (hj : l F ⬝ᵥ x j = 0) (n : j ≠ i) : Cl0 x l {i, j} := by
  obtain ⟨b, c, e, -⟩ := four h hi hj n
  exact (smp P e).1

/-- the facts on the stacked polytope at one point -/
structure Stk (Z : Φ → A → Prop) (Mk : Set Φ) : Prop where
  ed : ∀ (g : G3 (Zd Z Mk)) i i', ZI Z Mk (.inr (.inr g)) i → ZI Z Mk (.inr (.inr g)) i' → i ≠ i' → Clo (ZI Z Mk) {i, i'}
  un : ∀ a, ∃ g : G3 (Zd Z Mk), ZI Z Mk (.inr (.inr g)) (.inr (.inr a))
  con : ∀ i i', ¬ mkd Z Mk i → ¬ mkd Z Mk i' → Relation.ReflTransGen (adj Z Mk) i i'
  ex : ∃ i i', adj Z Mk i i'
  sep : Sep1 (Zd Z Mk)
  fc : ∀ F ∈ Mk, ∀ ρ : Set A, (∀ a ∈ ρ, Z F a) → Clo Z ρ → ∀ i, (∀ j, (∀ a ∈ ρ, ZI Z Mk j (.inr (.inr a))) → ZI Z Mk j i) → ∃ a ∈ ρ, i = .inr (.inr a)

variable {x : A → EV 5} {l : Φ → EV 5}

theorem polar (P : Pol x l) : Pol (fun v => l (nm Mk v)) x := by
  classical
  have : (fun v => l (nm Mk v)) = fun v => l (Equiv.sumCompl (· ∈ Mk) v) := by funext v; rcases v with v | v <;> rfl
  rw [this]; exact Pol.vre (Pol.dual P) _

theorem ptab (tab : ∀ F v, l F ⬝ᵥ x v = 0 ↔ Z F v) (a : A) (v : {F // F ∈ Mk} ⊕ {F // F ∉ Mk}) : x a ⬝ᵥ l (nm Mk v) = 0 ↔ Zd Z Mk a v := by rw [dotProduct_comm]; exact tab _ _

theorem psep (dis : ∀ F ∈ Mk, ∀ F' ∈ Mk, ∀ a, Z F a → Z F' a → F = F') : Sep1 (Zd Z Mk) := fun a m m' h h' => Subtype.ext (dis m.1 m.2 m'.1 m'.2 a h h')

theorem stk (P : Pol x l) (tab : ∀ F v, l F ⬝ᵥ x v = 0 ↔ Z F v) (dis : ∀ F ∈ Mk, ∀ F' ∈ Mk, ∀ a, Z F a → Z F' a → F = F') {c : ℝ} (D : Dep (fun v => l (nm Mk v)) x (Zd Z Mk) c) : Stk Z Mk := by
  classical
  have Pd : Pol (fun v => l (nm Mk v)) x := polar P
  have td := ptab (Mk := Mk) tab
  have sep := psep dis
  have T := trE_tab Pd td D
  have PI := Pol.dual (trE_pol Pd td sep D)
  have tI : ∀ j i, x3 (fun v => l (nm Mk v)) x (Zd Z Mk) c j ⬝ᵥ N3 x (Zd Z Mk) c i = 0 ↔ ZI Z Mk j i := fun j i => by rw [dotProduct_comm]; exact (T i j).2
  have ed : ∀ (g : G3 (Zd Z Mk)) i i', ZI Z Mk (.inr (.inr g)) i → ZI Z Mk (.inr (.inr g)) i' → i ≠ i' → Clo (ZI Z Mk) {i, i'} := fun g i i' h h' n => by
    have := clo_simp PI (F := .inr (.inr g)) (i := i) (j := i') (by
      have := trE_four g
      rw [← this]; exact Nat.card_congr (Equiv.subtypeEquivRight fun i => tI _ i)) ((tI _ _).2 h) ((tI _ _).2 h') n.symm
    exact fun v hv => this v fun F hF => (tI _ _).2 (hv F fun w hw => (tI _ _).1 (hF w hw))
  -- an unmarked facet at each vertex, with a simplex
  have un : ∀ a, ∃ g : G3 (Zd Z Mk), ZI Z Mk (.inr (.inr g)) (.inr (.inr a)) := fun a => by
    obtain ⟨q, hq⟩ := unm Pd td sep a
    obtain ⟨g, -, h⟩ := mkS Pd td sep hq
    exact ⟨g, h⟩
  have top : ∀ g : G3 (Zd Z Mk), ZI Z Mk (.inr (.inr g)) (.inl g.1.q) := fun g => rfl
  have rid : ∀ g : G3 (Zd Z Mk), ZI Z Mk (.inr (.inr g)) (.inr (.inl g.e)) := fun g => rfl
  have s1 : ∀ g : G3 (Zd Z Mk), adj Z Mk (.inl g.1.q) (.inr (.inl g.e)) := fun g => ⟨by simp, ed g _ _ (top g) (rid g) (by simp), mk1 _, mk2 _⟩
  have lift : ∀ {i i'}, Relation.ReflTransGen (adj Z Mk) i i' → Relation.ReflTransGen (adj Z Mk) i' i := fun h => by
    induction h with
    | refl => exact .refl
    | tail _ h ih => exact .head h.symm ih
  have H1 : ∀ i, ¬ mkd Z Mk i → ∃ G, Relation.ReflTransGen (adj Z Mk) i (.inl G) := fun i hi => by
    rcases i with G | e | a
    · exact ⟨G, .refl⟩
    · obtain ⟨q, q', -, h, -⟩ := e.2
      obtain ⟨g, -, g2⟩ := mkE3 Pd td e (q := q) (by rw [h]; exact .inl rfl)
      exact ⟨g.1.q, .single (g2 ▸ (s1 g).symm)⟩
    · obtain ⟨g, hg⟩ := un a
      exact ⟨g.1.q, .single ⟨by simp, ed g _ _ hg (top g) (by simp), hi, mk1 _⟩⟩
  have H2 : ∀ G G' : {F // F ∉ Mk}, Relation.ReflTransGen (adj Z Mk) (.inl G) (.inl G') := fun G G' => by
    have r := conn_off Pd (Set.range Sum.inl) (by
      rintro a _ ⟨m, rfl⟩ _ ⟨m', rfl⟩ h h'
      rw [sep a m m' ((td _ _).1 h) ((td _ _).1 h')]) (i := .inr G) (j := .inr G') (by rintro ⟨_, h⟩; cases h) (by rintro ⟨_, h⟩; cases h)
    have K : ∀ v, Relation.ReflTransGen (ET (fun v => l (nm Mk v)) x (Set.range Sum.inl)ᶜ) (.inr G) v → ∃ G1, v = .inr G1 ∧ Relation.ReflTransGen (adj Z Mk) (.inl G) (.inl G1) := fun v h => by
      induction h with
      | refl => exact ⟨G, rfl, .refl⟩
      | tail _ h ih =>
        rename_i u v _
        obtain ⟨G1, rfl, i2⟩ := ih
        obtain ⟨h1, h2, -, h4⟩ := h
        rcases v with m | G2
        · exact absurd ⟨m, rfl⟩ h4
        let e : E2 (Zd Z Mk) := ⟨{.inr G1, .inr G2}, G1, G2, fun k => h1 (by rw [k]), rfl, by rw [tab_eq' td]; exact h2⟩
        obtain ⟨g, g1, g2⟩ := mkE3 Pd td e (q := G1) (.inl rfl)
        obtain ⟨g', g1', g2'⟩ := mkE3 Pd td e (q := G2) (.inr rfl)
        have a1 := s1 g; have a2 := s1 g'
        rw [g1, g2] at a1; rw [g1', g2'] at a2
        exact ⟨G2, rfl, (i2.tail a1).tail a2.symm⟩
    obtain ⟨G1, e, h⟩ := K _ r
    rw [Sum.inr_injective e]; exact h
  refine ⟨ed, un, fun i i' hi hi' => ?_, ?_, sep, fun F hF ρ h1 h2 i hi => ?_⟩
  · obtain ⟨G, h⟩ := H1 i hi
    obtain ⟨G', h'⟩ := H1 i' hi'
    exact (h.trans (H2 G G')).trans (lift h')
  · obtain ⟨g, -⟩ := un (pol_ne P).some
    exact ⟨_, _, s1 g⟩
  · have h0 : ZI Z Mk (.inl ⟨F, hF⟩) i := hi (.inl ⟨F, hF⟩) h1
    rcases i with G | e | a
    · exact h0.elim
    · exact h0.elim
    refine ⟨a, ?_, rfl⟩
    by_contra k
    obtain ⟨F1, k1, k2⟩ : ∃ F1, (∀ w ∈ ρ, Z F1 w) ∧ ¬ Z F1 a := by by_contra q; push Not at q; exact k (h2 a q)
    -- a neighbour of F in the polar on which x_a grows
    have mm : ∀ F', ∃ v, nm Mk v = F' := fun F' => by
      by_cases q : F' ∈ Mk
      · exact ⟨.inl ⟨F', q⟩, rfl⟩
      · exact ⟨.inr ⟨F', q⟩, rfl⟩
    obtain ⟨v1, hv1⟩ := mm F1
    obtain ⟨p, hp⟩ := Pd.pos
    have cT : Cl0 (fun v => l (nm Mk v)) x {v | ∀ w ∈ ρ, Zd Z Mk w v} := fun v hv w hw => (td _ _).1 (hv w fun u hu => (td _ _).2 (hu w hw))
    have z0 : x a ⬝ᵥ l (nm Mk (.inl ⟨F, hF⟩)) = 0 := (td _ _).2 h0
    have pv : 0 < x a ⬝ᵥ l (nm Mk v1) := lt_of_le_of_ne (Pd.nn _ _) fun q => k2 (by have := (td _ _).1 q.symm; unfold Zd at this; rwa [hv1] at this)
    obtain ⟨v, v1', v2, v3, v4⟩ := climb Pd hp cT (x a) (q := .inl ⟨F, hF⟩) (w := v1) (fun w hw => h1 w hw) (fun w hw => by show Z (nm Mk v1) w; rw [hv1]; exact k1 w hw) (by
      show (x a ⬝ᵥ l (nm Mk (.inl ⟨F, hF⟩))) * _ < (x a ⬝ᵥ l (nm Mk v1)) * _
      rw [z0, zero_mul]; exact mul_pos pv (hp _))
    have v4 : (x a ⬝ᵥ l (nm Mk (.inl ⟨F, hF⟩))) * (p ⬝ᵥ l (nm Mk v)) < (x a ⬝ᵥ l (nm Mk v)) * (p ⬝ᵥ l (nm Mk (.inl ⟨F, hF⟩))) := v4
    rw [z0, zero_mul] at v4
    rcases v with m | G
    · obtain ⟨a1, -, -, ⟨b1, b2⟩, -⟩ := edge_two Pd v3
      exact v2 (by rw [sep a1 m ⟨F, hF⟩ ((td _ _).1 b2) ((td _ _).1 b1)])
    · let e : E1 (Zd Z Mk) := ⟨(G, ⟨F, hF⟩), by rw [Set.pair_comm, tab_eq' td]; exact v3⟩
      have := hi (.inr (.inl e)) fun w hw => ⟨v1' w hw, h1 w hw⟩
      have h3 : Zd Z Mk a (.inr G) := this.1
      have h3 := (td _ _).2 h3
      rw [h3, zero_mul] at v4; exact lt_irrefl _ v4

end

section

variable {A Φ : Type} [Fintype A] [Fintype Φ] {Z : Φ → A → Prop} {Mk : Set Φ}

/-- the names -/
def tu : {i : IX Z Mk // mkd Z Mk i} ⊕ {i : IX Z Mk // ¬ mkd Z Mk i} → IX Z Mk := Sum.elim Subtype.val Subtype.val

theorem tu_inj : Function.Injective (tu (Z := Z) (Mk := Mk)) := by
  rintro (a | a) (b | b) h
  · exact congrArg Sum.inl (Subtype.ext h)
  · exact absurd (show mkd Z Mk b.1 from (show a.1 = b.1 from h) ▸ a.2) b.2
  · exact absurd (show mkd Z Mk a.1 from (show a.1 = b.1 from h) ▸ b.2) a.2
  · exact congrArg Sum.inr (Subtype.ext h)

/-- the table after the change of names -/
def Z1 (j : JX Z Mk) (v : {i : IX Z Mk // mkd Z Mk i} ⊕ {i : IX Z Mk // ¬ mkd Z Mk i}) : Prop := ZI Z Mk j (tu v)

theorem clo_Z1 {u v} (h : Clo (ZI Z Mk) {tu u, tu v}) : Clo (Z1 (Z := Z) (Mk := Mk)) {u, v} := fun w hw => by
  have := h (tu w) fun F hF => hw F (by rintro _ (rfl | rfl); exacts [hF _ (.inl rfl), hF _ (.inr rfl)])
  rcases this with h | h; exacts [.inl (tu_inj h), .inr (tu_inj h)]

/-- (G1) -/
theorem Stk.g1 (K : Stk Z Mk) : (∀ w w', Relation.ReflTransGen (Edg (Z1 (Z := Z) (Mk := Mk))) w w') ∧ ∃ w w', Edg (Z1 (Z := Z) (Mk := Mk)) w w' := by
  have E : ∀ i i' (h : adj Z Mk i i'), Edg (Z1 (Z := Z) (Mk := Mk)) ⟨i, h.2.2.1⟩ ⟨i', h.2.2.2⟩ := fun i i' h =>
    ⟨fun k => h.1 (congrArg Subtype.val k), fun u hu => clo_Z1 (u := .inr ⟨i, h.2.2.1⟩) (v := .inr ⟨i', h.2.2.2⟩) h.2.1 u fun F hF => hu F (hF _ (.inl rfl)) (hF _ (.inr rfl))⟩
  refine ⟨fun w w' => ?_, ?_⟩
  · have : ∀ i, Relation.ReflTransGen (adj Z Mk) w.1 i → ∀ hi, Relation.ReflTransGen (Edg (Z1 (Z := Z) (Mk := Mk))) w ⟨i, hi⟩ := fun i h => by
      induction h with
      | refl => exact fun _ => .refl
      | tail _ h ih => exact fun hi => (ih h.2.2.1).tail (E _ _ h)
    exact this _ (K.con _ _ w.2 w'.2) w'.2
  · obtain ⟨i, i', h⟩ := K.ex
    exact ⟨_, _, E i i' h⟩

/-- (G2) -/
theorem Stk.g2 (K : Stk Z Mk) (a : {i : IX Z Mk // mkd Z Mk i}) (j : JX Z Mk) (hj : ∀ q, ¬ Z1 j (.inr q)) (ha : Z1 j (.inl a)) :
    (∃ q, Clo (Z1 (Z := Z) (Mk := Mk)) {.inr q, .inl a}) ∧ ∀ j', (∀ q, ¬ Z1 (Z := Z) (Mk := Mk) j' (.inr q)) → Z1 j' (.inl a) → j' = j := by
  have only : ∀ j : JX Z Mk, (∀ q, ¬ Z1 j (.inr q)) → ∃ F, j = .inl F := fun j hj => by
    rcases j with F | p | g
    · exact ⟨F, rfl⟩
    · exact absurd (show Z1 (.inr (.inl p)) (.inr ⟨.inl p.1.1, mk1 _⟩) from rfl) (hj _)
    · exact absurd (show Z1 (.inr (.inr g)) (.inr ⟨.inl g.1.q, mk1 _⟩) from rfl) (hj _)
  obtain ⟨F, rfl⟩ := only j hj
  revert ha
  obtain ⟨i, a0, rfl, -⟩ := a
  intro ha
  constructor
  · obtain ⟨g, hg⟩ := K.un a0
    exact ⟨⟨.inl g.1.q, mk1 _⟩, clo_Z1 (K.ed g _ _ (show ZI Z Mk (.inr (.inr g)) (.inl g.1.q) from rfl) hg (by simp [tu]))⟩
  · intro j' h1 h2
    obtain ⟨F', rfl⟩ := only j' h1
    rw [K.sep a0 F' F h2 ha]

end

/-- THEOREM 5.10 FOR MARKED FACETS: one 4-polytope type J for a whole family X_y with disjoint marked facets -/
def FacetJoin : Prop := ∀ (s : Type) [Fintype s] (E H : Finset (MvPolynomial s ℚ)), (Basic E H).Nonempty → ∀ (A Φ : Type) [Fintype A] [Fintype Φ] (x : Basic E H → A → EV 5) (l : Basic E H → Φ → EV 5) (Z : Φ → A → Prop),
  (∀ y, Pol (x y) (l y)) → (∀ y F a, l y F ⬝ᵥ x y a = 0 ↔ Z F a) → (∀ a k, Reg E H fun y => x y a k) → (∀ F k, Reg E H fun y => l y F k) →
  ∀ Mk : Set Φ, (∀ F ∈ Mk, ∀ F' ∈ Mk, ∀ a, Z F a → Z F' a → F = F') →
  ∃ (V : Type) (_ : Fintype V) (Q : Basic E H → V → Fin 4 → ℝ) (e : {a // ∃ F ∈ Mk, Z F a} → V), Function.Injective e ∧
    (∀ y, PU6.IsPolytope (Q y)) ∧ (∀ y y', PU6.IsCombIso (Q y) (Q y') (Equiv.refl V)) ∧ (∀ v k, Reg E H fun y => Q y v k) ∧
    (∀ F ∈ Mk, ∀ ρ : Set A, (∀ a ∈ ρ, Z F a) → Clo Z ρ → ∀ y, PU6.IsFace (Q y) (e '' {a | a.1 ∈ ρ})) ∧
    ∀ y0, ∃ Θ : PT4.G.Cls (Q y0) ≃ₜ Basic E H, PT4.G.Biregular Θ.toEquiv ∧ (∀ (w : PT4.G.Real (Q y0)) (y : Basic E H), Θ (PT4.G.cl w) = y ↔ PU6.IsProjIso (Q y) w.1 (Equiv.refl V)) ∧
      ∀ w : PT4.G.Real (Q y0), ∃ (T : Eh 4 ≃ₗ[ℝ] EV 5) (c : {a // ∃ F ∈ Mk, Z F a} → ℝ), ∀ a, 0 < c a ∧ T (hom w.1 (e a)) = c a • x (Θ (PT4.G.cl w)) a.1

theorem facetJoin : FacetJoin := by
  intro s _ E H ne A Φ _ _ x l Z P tab xr lr Mk dis
  classical
  have Pd : ∀ y, Pol (fun v => l y (nm Mk v)) (x y) := fun y => polar (P y)
  have td : ∀ y a v, x y a ⬝ᵥ l y (nm Mk v) = 0 ↔ Zd Z Mk a v := fun y => ptab (tab y)
  obtain ⟨c, cr, D⟩ := dep_reg Pd td (fun v a => lr _ a) xr
  let y0 : Basic E H := ⟨_, ne.some_mem⟩
  have K := stk (P y0) (tab y0) dis (D y0)
  have sep := psep dis
  let _ : Fintype {i : IX Z Mk // mkd Z Mk i} := Fintype.ofFinite _
  let _ : Fintype {i : IX Z Mk // ¬ mkd Z Mk i} := Fintype.ofFinite _
  let x1 : Basic E H → {i : IX Z Mk // mkd Z Mk i} ⊕ {i : IX Z Mk // ¬ mkd Z Mk i} → EV 5 := fun y v => N3 (x y) (Zd Z Mk) (c y) (tu v)
  let l1 : Basic E H → JX Z Mk → EV 5 := fun y j => x3 (fun v => l y (nm Mk v)) (x y) (Zd Z Mk) (c y) j
  have P1 : ∀ y, Pol (x1 y) (l1 y) := fun y => by
    have : x1 y = fun v => N3 (x y) (Zd Z Mk) (c y) (Equiv.sumCompl (mkd Z Mk) v) := by funext v; rcases v with v | v <;> rfl
    rw [this]; exact Pol.vre (Pol.dual (trE_pol (Pd y) (td y) sep (D y))) _
  have t1 : ∀ y j v, l1 y j ⬝ᵥ x1 y v = 0 ↔ Z1 j v := fun y j v => by rw [dotProduct_comm]; exact (trE_tab (Pd y) (td y) (D y) (tu v) j).2
  obtain ⟨c', TF⟩ := trF_top ne P1 t1 (fun v a => N3_reg xr cr (tu v) a) (fun j a => x3_reg (fun v a => lr _ a) xr cr j a) K.g1 K.g2
  obtain ⟨V, _, Q, e, ei, -, q1, q2, q3, q4, q5, q6, -, q8, q9⟩ := glueThm3 s E H ne _ _ _ _ _ _ TF 0
  let ι : {a // ∃ F ∈ Mk, Z F a} → {i : IX Z Mk // mkd Z Mk i} := fun a => ⟨.inr (.inr a.1), a.1, rfl, a.2⟩
  have ιi : Function.Injective ι := fun a b h => Subtype.ext (Sum.inr_injective (Sum.inr_injective (congrArg Subtype.val h)))
  refine ⟨V, inferInstance, Q, fun a => e (ι a), ei.comp ιi, q1, q2, q8, fun F hF ρ h1 h2 y => ?_, fun y0 => ?_⟩
  · have := q6 (ι '' {a | a.1 ∈ ρ}) (ZF_clo fun v hv => by
      obtain ⟨a, ha, h⟩ := K.fc F hF ρ h1 h2 (tu v) fun j hj => hv j (by rintro _ ⟨a, ha, rfl⟩; exact hj a.1 ha)
      exact ⟨ι ⟨a, F, hF, h1 a ha⟩, ⟨_, ha, rfl⟩, tu_inj h.symm⟩) y
    rwa [Set.image_image] at this
  · obtain ⟨Θ, h1, h2⟩ := q9 y0
    refine ⟨Θ, h1, h2, fun w => ?_⟩
    obtain ⟨T, c, hc, -⟩ := q5 _ V w.1 (Equiv.refl V) ((h2 w _).1 rfl)
    exact ⟨T, fun a => c (ι a), fun a => hc (ι a)⟩

end PT4.Jc
