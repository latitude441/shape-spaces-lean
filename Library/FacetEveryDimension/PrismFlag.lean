/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetEveryDimension.PrismGeo
public import Library.MarkedSym.Dih

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The complete flags of A D-polytope and the names `Comb`.
WORDS. x : V -> E vectors, faces Z = `Vf x Z`, rank rk x Z. A chain of length n: faces Z 0 <= .. <= Z n with rk (Z i) = i. A flag: a chain of length D+1 = rank of all, so Z 0 is empty and Z (D+1) is all; its D faces are Z 1, .., Z D. The corner of a flag g lies on the forms Z 1, .., Z D and the top; the edge number a at g leaves out Z (a+1), it goes to the flag that differs there. An edge is a pair of flags, listed in one order only.
(chains) `coatom` goes down from a face, `cover` goes up: each face is in a flag, each chain is a part of a flag. (flip) between Z a and Z (a+2) there are exactly two faces (`diamond`, `two`).
(connected) `conn_ch`, induction on the length: let K be the end of the two chains. The set S of the facets F of K such that all chains through F are reached from the first chain is not empty (induction, inside of the facet) and closed under F -> H for F n H a facet of F: take a chain that ends with F n H, F, K and change F to H. By `conn` S is the set of all facets of K.

Notes on the statements. For each D >= 2 and each polytope type; no table, no cited theorem.

=== STATEMENTS
* flag_comb : The complete flags of a D-polytope, D >= 2: each face is in a flag, exactly one other flag differs in one given face, and any two flags are joined by such steps; so the flags give the names `Comb` (`flag_comb`).
* two_ex : Exactly two faces between R and K
-/

/-! # Facet every dimension: prism flag

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Filter Topology

namespace PT4.Dm.Prm

open PT4.GConv PT4.Mk

section

variable {V E : Type} [Finite V] [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {x : V → E}

omit [Finite V] in
theorem ssub {Z K : Set V} (h : rk x Z < rk x K) (hs : Z ⊆ K) : Z ⊂ K := lt_of_le_of_ne hs fun k => by rw [k] at h; exact lt_irrefl _ h

/-- exactly two faces between R and K -/
theorem two_ex {R K : Set V} (hR : Vf x R) (hK : Vf x K) (hs : R ⊆ K) (hr : rk x R + 2 = rk x K) {H : Set V} (hH : Cov x H K) (rH : R ⊆ H) :
    ∃ H', H' ≠ H ∧ Cov x H' K ∧ R ⊆ H' ∧ ∀ J, Cov x J K → R ⊆ J → J ≠ H → J = H' := by
  obtain ⟨H1, b1, b2, b3, b4, b5⟩ := diamond hR hH.1 hK rH hH.2.1
  have c1 : Cov x H1 K := ⟨b1, ssub (x := x) (by omega) b3, by omega⟩
  have ne : H ≠ H1 := fun k => by
    obtain ⟨j, j1, j2⟩ := Set.exists_of_ssubset b2
    exact j2 (b4 j j1 (k ▸ j1))
  exact ⟨H1, ne.symm, c1, b2.1, fun J hJ rJ q => (two hH c1 hJ hR rH b2.1 rJ hr ne).resolve_left q⟩

/-! ## 1. Chains -/
/-- a chain of faces of the ranks 0, .., n -/
def Ch (x : V → E) (n : ℕ) (Z : ℕ → Set V) : Prop := (∀ i, i ≤ n → Vf x (Z i) ∧ rk x (Z i) = i) ∧ ∀ i j, i ≤ j → j ≤ n → Z i ⊆ Z j

/-- one face more -/
noncomputable def ext (n : ℕ) (Z : ℕ → Set V) (K : Set V) : ℕ → Set V := fun i => if i ≤ n then Z i else K

omit [Finite V] in
theorem ext_le {n : ℕ} {Z : ℕ → Set V} {K : Set V} {i} (h : i ≤ n) : ext n Z K i = Z i := ite_eq_left h

omit [Finite V] in
theorem ext_top {n : ℕ} {Z : ℕ → Set V} {K : Set V} : ext n Z K (n + 1) = K := ite_eq_right (by omega)

omit [Finite V] [FiniteDimensional ℝ E] in
theorem Ch.ext {n : ℕ} {Z : ℕ → Set V} (h : Ch x n Z) {K : Set V} (hK : Vf x K) (hr : rk x K = n + 1) (hs : Z n ⊆ K) : Ch x (n + 1) (ext n Z K) := by
  refine ⟨fun i hi => ?_, fun i j hij hj => ?_⟩
  · rcases Nat.lt_or_ge n i with q | q
    · obtain rfl : i = n + 1 := by omega
      rw [ext_top]; exact ⟨hK, hr⟩
    · rw [ext_le q]; exact h.1 i q
  · rcases Nat.lt_or_ge n j with q | q
    · obtain rfl : j = n + 1 := by omega
      rw [ext_top]
      rcases Nat.lt_or_ge n i with q' | q'
      · obtain rfl : i = n + 1 := by omega
        rw [ext_top]
      · rw [ext_le q']; exact (h.2 i n q' le_rfl).trans hs
    · rw [ext_le q, ext_le (hij.trans q)]; exact h.2 i j hij q

theorem ch_down (h0 : Vf x ∅) : ∀ (n : ℕ) (K : Set V), Vf x K → rk x K = n → ∃ Z, Ch x n Z ∧ Z n = K := by
  intro n
  induction n with
  | zero => exact fun K hK hr => ⟨fun _ => K, ⟨fun i hi => ⟨hK, by rw [hr]; omega⟩, fun _ _ _ _ => le_rfl⟩, rfl⟩
  | succ n ih =>
    intro K hK hr
    obtain ⟨H, -, h1, h2, h3⟩ := coatom hK _ ∅ rfl h0 (ssub (x := x) (by rw [rk_empty]; omega) (Set.empty_subset _))
    obtain ⟨Z, c, e⟩ := ih H h1 (by omega)
    exact ⟨_, c.ext hK hr (by rw [e]; exact h2.1), ext_top⟩

theorem ch_up {N : ℕ} (hN : rk x Set.univ = N) : ∀ (k n : ℕ) (Z : ℕ → Set V), n + k = N → Ch x n Z → ∃ Z', Ch x N Z' ∧ ∀ i, i ≤ n → Z' i = Z i := by
  intro k
  induction k with
  | zero => intro n Z h c; obtain rfl : n = N := by omega
            exact ⟨Z, c, fun _ _ => rfl⟩
  | succ k ih =>
    intro n Z h c
    obtain ⟨H, h1, h2, h3, h4⟩ := cover (c.1 n le_rfl).1 _ Set.univ rfl (vf_univ x) (ssub (x := x) (by rw [(c.1 n le_rfl).2, hN]; omega) (Set.subset_univ _))
    obtain ⟨Z', c', e⟩ := ih (n + 1) _ (by omega) (c.ext h1 (by rw [h4, (c.1 n le_rfl).2]) h2.1)
    exact ⟨Z', c', fun i hi => by rw [e i (by omega), ext_le hi]⟩

/-- one step: two chains to K that differ in at most one face -/
def Rs (x : V → E) (n : ℕ) (K : Set V) (Z Z' : ℕ → Set V) : Prop := Ch x n Z ∧ Ch x n Z' ∧ Z n = K ∧ Z' n = K ∧ ∃ k, ∀ i, i ≤ n → i ≠ k → Z i = Z' i

/-- CONNECTED -/
theorem conn_ch (h0 : Vf x ∅) : ∀ (n : ℕ) (K : Set V) (Z Z' : ℕ → Set V), Ch x n Z → Ch x n Z' → Z n = K → Z' n = K → Relation.ReflTransGen (Rs x n K) Z Z' := by
  intro n
  induction n with
  | zero => exact fun K Z Z' c c' e e' => .single ⟨c, c', e, e', 0, fun i hi q => absurd (Nat.le_zero.1 hi) q⟩
  | succ n ih =>
    intro K Z Z' c c' e e'
    have hK : Vf x K := e ▸ (c.1 _ le_rfl).1
    have rK : rk x K = n + 1 := e ▸ (c.1 _ le_rfl).2
    -- a path inside of a facet F of K
    have up : ∀ (F : Set V), F ⊆ K → ∀ W W', Ch x (n + 1) W → Ch x (n + 1) W' → W (n + 1) = K → W' (n + 1) = K → W n = F → W' n = F → Relation.ReflTransGen (Rs x (n + 1) K) W W' := by
      intro F hF W W' d d' f f' g g'
      have dn : ∀ {W}, Ch x (n + 1) W → Ch x n W := fun d => ⟨fun i hi => d.1 i (by omega), fun i j a b => d.2 i j a (by omega)⟩
      have p := ih F W W' (dn d) (dn d') g g'
      have lft : ∀ {U}, Ch x n U → U n = F → Ch x (n + 1) (ext n U K) := fun d g => d.ext hK rK (by rw [g]; exact hF)
      have same : ∀ {W}, W (n + 1) = K → ∀ i, i ≤ n + 1 → W i = ext n W K i := fun {W} f i hi => by
        rcases Nat.lt_or_ge n i with q | q
        · obtain rfl : i = n + 1 := by omega
          rw [ext_top, f]
        · rw [ext_le q]
      have q := Relation.ReflTransGen.lift (p := Rs x (n + 1) K) (fun U => ext n U K) (fun U U' (h : Rs x n F U U') => by
        obtain ⟨u1, u2, u3, u4, k, hk⟩ := h
        refine ⟨lft u1 u3, lft u2 u4, ext_top, ext_top, k, fun i hi ik => ?_⟩
        show ext n U K i = ext n U' K i
        rcases Nat.lt_or_ge n i with q | q
        · obtain rfl : i = n + 1 := by omega
          rw [ext_top, ext_top]
        · rw [ext_le q, ext_le q]; exact hk i q ik) _ _ p
      refine .head ⟨d, lft (dn d) g, f, ext_top, n + 2, fun i hi _ => same f i hi⟩ (q.tail ⟨lft (dn d') g', d', ext_top, f', n + 2, fun i hi _ => (same f' i hi).symm⟩)
    have cv : ∀ {W}, Ch x (n + 1) W → W (n + 1) = K → Cov x (W n) K := fun {W} d f => by
      have a := d.1 n (by omega)
      have s : W n ⊆ K := f ▸ d.2 n (n + 1) (by omega) le_rfl
      exact ⟨a.1, ssub (x := x) (by rw [a.2, rK]; omega) s, by rw [a.2, rK]⟩
    have key := conn h0 hK (fun F => Cov x F K ∧ ∀ W, Ch x (n + 1) W → W (n + 1) = K → W n = F → Relation.ReflTransGen (Rs x (n + 1) K) Z W) (fun _ h => h.1) (F0 := Z n)
      ⟨cv c e, fun W d f g => up (Z n) (cv c e).2.1.1 Z W c d e f rfl g⟩ (fun F H hF hH hFH => by
        refine ⟨hH, fun W d f g => ?_⟩
        have rF : rk x F = n := by have := hF.1.2.2; omega
        have rH : rk x H = n := by have := hH.2.2; omega
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hFH.2.2; omega⟩
        obtain ⟨U, u1, u2⟩ := ch_down h0 m (F ∩ H) hFH.1 (by have := hFH.2.2; omega)
        have w1 : Ch x (m + 1) (ext m U F) := u1.ext hF.1.1 rF (by rw [u2]; exact Set.inter_subset_left)
        have w2 : Ch x (m + 1) (ext m U H) := u1.ext hH.1 rH (by rw [u2]; exact Set.inter_subset_right)
        have v1 : Ch x (m + 2) (ext (m + 1) (ext m U F) K) := w1.ext hK rK (by rw [ext_top]; exact hF.1.2.1.1)
        have v2 : Ch x (m + 2) (ext (m + 1) (ext m U H) K) := w2.ext hK rK (by rw [ext_top]; exact hH.2.1.1)
        have p1 := hF.2 _ v1 ext_top (by rw [ext_le le_rfl, ext_top])
        have p2 : Rs x (m + 2) K (ext (m + 1) (ext m U F) K) (ext (m + 1) (ext m U H) K) := ⟨v1, v2, ext_top, ext_top, m + 1, fun i hi ik => by
          rcases Nat.lt_or_ge (m + 1) i with q | q
          · obtain rfl : i = m + 2 := by omega
            rw [ext_top, ext_top]
          · rw [ext_le q, ext_le q, ext_le (by omega), ext_le (by omega)]⟩
        exact (p1.tail p2).trans (up H hH.2.1.1 _ W v2 d ext_top f (by rw [ext_le le_rfl, ext_top]) g)) (Z' n) (cv c' e')
    exact key.2 Z' c' e' rfl

variable (x) in
/-- the complete flags -/
abbrev Flg (D : ℕ) : Type := {Z : ℕ → Set V // Ch x (D + 1) Z ∧ ∀ i, D < i → Z i = Set.univ}

variable (x) in
/-- the faces that are neither empty nor all -/
abbrev Fcs (D : ℕ) : Type := {Z : Set V // Vf x Z ∧ 1 ≤ rk x Z ∧ rk x Z ≤ D}

instance {D : ℕ} : Finite (Fcs x D) := inferInstanceAs (Finite {Z : Set V // _})

instance {D : ℕ} : Finite (Flg x D) := by
  refine Finite.of_injective (fun (g : Flg x D) (i : Fin (D + 1)) => g.1 i) fun g g' h => Subtype.ext (funext fun i => ?_)
  rcases Nat.lt_or_ge D i with q | q
  · rw [g.2.2 i q, g'.2.2 i q]
  · exact congrFun h ⟨i, by omega⟩

variable {D : ℕ} (hr : rk x Set.univ = D + 1)

include hr

theorem mk_flag {Z : ℕ → Set V} (c : Ch x (D + 1) Z) : Ch x (D + 1) (ext D Z Set.univ) ∧ ∀ i, D < i → ext D Z Set.univ i = Set.univ := by
  refine ⟨Ch.ext ⟨fun i hi => c.1 i (by omega), fun i j a b => c.2 i j a (by omega)⟩ (vf_univ x) hr (Set.subset_univ _), fun i hi => ite_eq_right (by omega)⟩

omit hr in
theorem Flg.zero (h0 : Vf x ∅) (g : Flg x D) : g.1 0 = ∅ := by
  have := (g.2.1.1 0 (Nat.zero_le _)).2
  exact (eq_of_rk h0 (Set.empty_subset _) (by rw [this]; exact Nat.zero_le _)).symm

omit hr in
theorem Flg.eq (h0 : Vf x ∅) {g g' : Flg x D} (h : ∀ i, i < D → g.1 (i + 1) = g'.1 (i + 1)) : g = g' := by
  refine Subtype.ext (funext fun i => ?_)
  rcases i with _ | i
  · rw [g.zero h0, g'.zero h0]
  · rcases Nat.lt_or_ge i D with q | q
    · exact h i q
    · rw [g.2.2 _ (by omega), g'.2.2 _ (by omega)]

/-- a flag through a chain -/
theorem flag_through {n : ℕ} (hn : n ≤ D) {Z : ℕ → Set V} (c : Ch x n Z) : ∃ g : Flg x D, ∀ i, i ≤ n → g.1 i = Z i := by
  obtain ⟨Z', c', e⟩ := ch_up hr (D + 1 - n) n Z (by omega) c
  exact ⟨⟨_, mk_flag hr c'⟩, fun i hi => by rw [← e i hi]; exact ext_le (by omega)⟩

/-- the two flags differ exactly in the face number a + 1 -/
def Df (g g' : Flg x D) (a : ℕ) : Prop := (∀ i, i ≠ a → g.1 (i + 1) = g'.1 (i + 1)) ∧ g.1 (a + 1) ≠ g'.1 (a + 1)

omit hr in
theorem Df.symm {g g' : Flg x D} {a : ℕ} (h : Df g g' a) : Df g' g a := ⟨fun i hi => (h.1 i hi).symm, h.2.symm⟩

omit hr in
theorem Df.uniq {g g' : Flg x D} {a b : ℕ} (h : Df g g' a) (h' : Df g g' b) : a = b := by
  by_contra q; exact h'.2 (h.1 b (Ne.symm q))

omit hr in
/-- THE FLIP -/
theorem flip (h0 : Vf x ∅) (g : Flg x D) (a : ℕ) (ha : a < D) : ∃ g', Df g g' a ∧ ∀ g'', Df g g'' a → g'' = g' := by
  have c := g.2.1
  have a0 := c.1 a (by omega)
  have a1 := c.1 (a + 1) (by omega)
  have a2 := c.1 (a + 2) (by omega)
  have cv : ∀ (g : Flg x D), Cov x (g.1 (a + 1)) (g.1 (a + 2)) := fun g => by
    have a1 := g.2.1.1 (a + 1) (by omega)
    have a2 := g.2.1.1 (a + 2) (by omega)
    exact ⟨a1.1, ssub (x := x) (by omega) (g.2.1.2 _ _ (by omega) (by omega)), by omega⟩
  obtain ⟨H, h1, h2, h3, h4⟩ := two_ex a0.1 a2.1 (c.2 _ _ (by omega) (by omega)) (by omega) (cv g) (c.2 _ _ (by omega) (by omega))
  classical
  let Z := Function.update g.1 (a + 1) H
  have z1 : Z (a + 1) = H := Function.update_self _ _ _
  have z2 : ∀ i, i ≠ a + 1 → Z i = g.1 i := fun i hi => Function.update_of_ne hi _ _
  have cZ : Ch x (D + 1) Z := by
    refine ⟨fun i hi => ?_, fun i j hij hj => ?_⟩
    · by_cases q : i = a + 1
      · subst q; rw [z1]; exact ⟨h2.1, by have := h2.2.2; omega⟩
      · rw [z2 i q]; exact c.1 i hi
    · by_cases q : i = a + 1
      · by_cases q' : j = a + 1
        · rw [q, q']
        · rw [q, z1, z2 j q']; exact h2.2.1.1.trans (c.2 _ _ (by omega) hj)
      · by_cases q' : j = a + 1
        · rw [q', z1, z2 i q]; exact (c.2 i a (by omega) (by omega)).trans h3
        · rw [z2 i q, z2 j q']; exact c.2 i j hij hj
  refine ⟨⟨Z, cZ, fun i hi => by rw [z2 i (by omega)]; exact g.2.2 i hi⟩, ⟨fun i hi => (z2 _ (by omega)).symm, by show g.1 (a + 1) ≠ Z (a + 1); rw [z1]; exact h1.symm⟩, fun g'' h => ?_⟩
  refine Flg.eq h0 fun i hi => ?_
  show g''.1 (i + 1) = Z (i + 1)
  by_cases q : i = a
  · subst q
    rw [z1]
    refine h4 _ ?_ ?_ h.2.symm
    · rw [h.1 (i + 1) (by omega)]; exact cv g''
    · have : g.1 i = g''.1 i := by
        rcases i with _ | i
        · rw [g.zero h0, g''.zero h0]
        · exact h.1 i (by omega)
      rw [this]; exact g''.2.1.2 _ _ (by omega) (by omega)
  · rw [z2 _ (by omega)]; exact (h.1 i q).symm

omit [Finite V] [FiniteDimensional ℝ E] hr in
theorem Flg.ok (g : Flg x D) {k : ℕ} (h1 : 1 ≤ k) (h : k ≤ D) : Vf x (g.1 k) ∧ 1 ≤ rk x (g.1 k) ∧ rk x (g.1 k) ≤ D := by
  have := g.2.1.1 k (by omega)
  exact ⟨this.1, by rw [this.2]; exact h1, by rw [this.2]; exact h⟩

/-- the faces of a flag, by number -/
noncomputable def fc (hD : 0 < D) (g : Flg x D) (i : ℕ) : Fcs x D :=
  if h : i < D then ⟨g.1 (i + 1), g.ok (Nat.le_add_left 1 i) h⟩ else ⟨g.1 1, g.ok le_rfl hD⟩

omit [Finite V] [FiniteDimensional ℝ E] hr in
theorem fc_val (hD : 0 < D) (g : Flg x D) {i : ℕ} (h : i < D) : (fc hD g i).1 = g.1 (i + 1) := by
  have : fc hD g i = ⟨g.1 (i + 1), g.ok (Nat.le_add_left 1 i) h⟩ := dite_eq_left h
  rw [this]

variable (h0 : Vf x ∅) (h1 : ∀ i, Vf x {i}) (hD : 2 ≤ D)

include h0 h1 hD

theorem flag_pos : Pos D (Subtype.val : Fcs x D → Set V) (fun τ => rk x τ.1) (fc (x := x) (D := D) (by omega)) where
  r1 τ := τ.2.2
  rl σ τ h := ⟨rk_mono h, fun q => Subtype.ext (eq_of_rk σ.2.1 h q.ge)⟩
  ne τ := by
    rw [Set.nonempty_iff_ne_empty]; intro q
    have := τ.2.2.1; rw [q, rk_empty] at this; omega
  nu τ := by
    by_contra q; push Not at q
    have := τ.2.2.2; rw [Set.eq_univ_of_forall q, hr] at this; omega
  int σ τ h := ⟨⟨σ.1 ∩ τ.1, inter_face σ.2.1 τ.2.1, by
    obtain ⟨b, hb⟩ := h
    have := rk_mono (x := x) (Set.singleton_subset_iff.2 hb); rw [rk_single h0] at this; exact this, (rk_mono Set.inter_subset_left).trans σ.2.2.2⟩, rfl⟩
  cr g i hi := by rw [fc_val _ g hi]; exact (g.2.1.1 (i + 1) (by omega)).2
  cm g i j hij hj := by rw [fc_val _ g hj, fc_val _ g (by omega)]; exact g.2.1.2 _ _ (by omega) (by omega)
  full d d1 d2 := by
    let Z : ℕ → Set V := fun i => Nat.casesOn i ∅ fun i => (d i).1
    have c : Ch x D Z := by
      refine ⟨fun i hi => ?_, fun i j hij hj => ?_⟩
      · rcases i with _ | i
        · exact ⟨h0, rk_empty x⟩
        · exact ⟨(d i).2.1, d1 i (by omega)⟩
      · rcases i with _ | i
        · exact Set.empty_subset _
        · rcases j with _ | j
          · omega
          · exact d2 i j (by omega) (by omega)
    obtain ⟨g, hg⟩ := flag_through hr le_rfl c
    exact ⟨g, fun i hi => Subtype.ext (by rw [fc_val _ g hi, hg (i + 1) (by omega)])⟩
  two b := by
    obtain ⟨Z, c, e⟩ := ch_down h0 1 {b} (h1 b) (rk_single h0 b)
    obtain ⟨g, hg⟩ := flag_through hr (by omega) c
    obtain ⟨g', h, -⟩ := flip h0 g 1 (by omega)
    have b1 : b ∈ g.1 1 := by rw [hg 1 le_rfl, e]; rfl
    refine ⟨g, g', 1, by omega, fun q => h.2 ?_, ?_, ?_⟩
    · have := congrArg Subtype.val q
      rwa [fc_val _ g (by omega), fc_val _ g' (by omega)] at this
    · rw [fc_val _ g (by omega)]; exact b1
    · rw [fc_val _ g' (by omega), ← h.1 0 (by omega)]; exact b1

omit h1 hD in
theorem flag_ne : Nonempty (Flg x D) := by
  obtain ⟨Z, c, -⟩ := ch_down h0 0 ∅ h0 (rk_empty x)
  exact ⟨(flag_through hr (Nat.zero_le _) c).choose⟩

/-! ## 3. The names -/
theorem flag_comb : ∃ (L : Type) (_ : Finite L) (_ : Nonempty L) (C : Comb D (Flg x D) (Fcs x D ⊕ Unit) L V), (∀ g (m : Fin (D + 1)), C.Hv g m = if m.1 < D then .inl (fc (by omega) g m.1) else .inr ()) ∧
    (∀ τ b, C.Zn (.inl τ) b ↔ b ∈ τ.1) ∧ ∀ o b, ¬ C.Zn (.inr o) b := by
  classical
  have hD0 : 0 < D := by omega
  obtain ⟨ν, hν⟩ := Countable.exists_injective_nat (Flg x D)
  let L : Type := {p : Flg x D × Flg x D // ν p.1 < ν p.2 ∧ ∃ a : Fin D, Df p.1 p.2 a.1}
  have Lf : Finite L := inferInstanceAs (Finite {p : Flg x D × Flg x D // _})
  choose fl f1 f2 using fun (g : Flg x D) (a : Fin D) => flip h0 g a.1 a.2
  choose al ha using fun l : L => l.2.2
  let Hv : Flg x D → Fin (D + 1) → Fcs x D ⊕ Unit := fun g m => if m.1 < D then .inl (fc hD0 g m.1) else .inr ()
  let rr : Fcs x D ⊕ Unit → ℕ := Sum.elim (fun τ => rk x τ.1 - 1) fun _ => D
  have rH : ∀ g m, rr (Hv g m) = m.1 := fun g m => by
    by_cases k : m.1 < D
    · simp only [Hv, ite_eq_left k]
      show rk x (fc hD0 g m.1).1 - 1 = _
      rw [fc_val _ g k, (g.2.1.1 (m.1 + 1) (by omega)).2]; omega
    · simp only [Hv, ite_eq_right k]; show D = _; omega
  have num : ∀ {g g' m m'}, Hv g m = Hv g' m' → m = m' := fun {g g' m m'} h => Fin.ext (by rw [← rH g m, h, rH])
  have fac : ∀ {g g' : Flg x D} {m : Fin (D + 1)}, m.1 < D → Hv g m = Hv g' m → g.1 (m.1 + 1) = g'.1 (m.1 + 1) := fun {g g' m} k h => by
    simp only [Hv, ite_eq_left k] at h
    have := congrArg Subtype.val (Sum.inl_injective h)
    rwa [fc_val _ g k, fc_val _ g' k] at this
  have off : ∀ {g g' : Flg x D} {a : Fin D} {m : Fin (D + 1)}, Df g g' a.1 → m ≠ a.castSucc → Hv g m = Hv g' m := fun {g g' a m} h k => by
    by_cases q : m.1 < D
    · simp only [Hv, ite_eq_left q]
      exact congrArg _ (Subtype.ext (by rw [fc_val _ g q, fc_val _ g' q]; exact h.1 _ fun e => k (Fin.ext e)))
    · simp only [Hv, ite_eq_right q]
  have nf : ∀ g a, ν g ≠ ν (fl g a) := fun g a q => (f1 g a).2 (by rw [← hν q])
  let ed : Flg x D → Fin D → L := fun g a => if h : ν g < ν (fl g a) then ⟨(g, fl g a), h, a, f1 g a⟩ else ⟨(fl g a, g), lt_of_le_of_ne (not_lt.1 h) (nf g a).symm, a, (f1 g a).symm⟩
  have ed1 : ∀ g a, ν g < ν (fl g a) → (ed g a).1 = (g, fl g a) := fun g a h => by simp only [ed, dite_eq_left h]
  have ed2 : ∀ g a, ¬ ν g < ν (fl g a) → (ed g a).1 = (fl g a, g) := fun g a h => by simp only [ed, dite_eq_right h]
  have aled : ∀ g a, al (ed g a) = a := fun g a => Fin.ext (by
    have := ha (ed g a)
    by_cases h : ν g < ν (fl g a)
    · rw [ed1 g a h] at this; exact this.uniq (f1 g a)
    · rw [ed2 g a h] at this; exact this.uniq (f1 g a).symm)
  have fl1 : ∀ l : L, fl l.1.1 (al l) = l.1.2 := fun l => (f2 _ _ _ (ha l)).symm
  have fl2 : ∀ l : L, fl l.1.2 (al l) = l.1.1 := fun l => (f2 _ _ _ (ha l).symm).symm
  -- a flag that has all faces of the edge is one of its ends
  have only : ∀ (l : L) (v : Flg x D), (∀ i : Fin D, ∃ m, Hv v m = Hv l.1.1 ((al l).castSucc.succAbove i)) → v = l.1.1 ∨ v = l.1.2 := fun l v h => by
    have e : ∀ i, i ≠ (al l).1 → v.1 (i + 1) = l.1.1.1 (i + 1) := fun i hi => by
      rcases Nat.lt_or_ge i D with q | q
      · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (x := (⟨i, by omega⟩ : Fin (D + 1))) (y := (al l).castSucc) fun e => hi (congrArg Fin.val e)
        obtain ⟨m, hm⟩ := h k
        rw [hk] at hm
        obtain rfl := num hm
        exact fac (m := ⟨i, by omega⟩) q hm
      · rw [v.2.2 _ (by omega), l.1.1.2.2 _ (by omega)]
    by_cases q : v.1 ((al l).1 + 1) = l.1.1.1 ((al l).1 + 1)
    · refine .inl (Flg.eq h0 fun i _ => ?_)
      by_cases k : i = (al l).1
      · rw [k]; exact q
      · exact e i k
    · exact .inr ((f2 _ _ v ⟨fun i hi => (e i hi).symm, Ne.symm q⟩).trans (fl1 l))
  have lastH : ∀ g, Hv g (Fin.last D) = .inr () := fun g => by simp only [Hv]; exact ite_eq_right (by simp)
  -- the steps of the graph
  have mkD : ∀ {Z} (c : Ch x (D + 1) Z), ∀ i, i ≤ D → (⟨_, mk_flag hr c⟩ : Flg x D).1 i = Z i := fun c i hi => ext_le hi
  have st1 : ∀ {Z Z'} (c : Ch x (D + 1) Z) (c' : Ch x (D + 1) Z'), (∃ k, ∀ i, i ≤ D + 1 → i ≠ k → Z i = Z' i) →
      Relation.ReflTransGen (fun v w => ∃ l : L, (v = l.1.1 ∧ w = l.1.2) ∨ (v = l.1.2 ∧ w = l.1.1)) (⟨_, mk_flag hr c⟩ : Flg x D) ⟨_, mk_flag hr c'⟩ := fun {Z Z'} c c' ⟨k, hk⟩ => by
    set g : Flg x D := ⟨_, mk_flag hr c⟩ with hg
    set g' : Flg x D := ⟨_, mk_flag hr c'⟩ with hg'
    by_cases q : g = g'
    · rw [q]
    · obtain ⟨a, a1, a2⟩ : ∃ a, a < D ∧ g.1 (a + 1) ≠ g'.1 (a + 1) := by
        by_contra k; push Not at k; exact q (Flg.eq h0 k)
      have ak : a + 1 = k := by
        by_contra k'; exact a2 (by rw [mkD c _ (by omega), mkD c' _ (by omega)]; exact hk _ (by omega) k')
      have d : Df g g' a := ⟨fun i hi => by
        rcases Nat.lt_or_ge i D with q | q
        · rw [mkD c _ (by omega), mkD c' _ (by omega)]; exact hk _ (by omega) (by omega)
        · rw [g.2.2 _ (by omega), g'.2.2 _ (by omega)], a2⟩
      rcases lt_or_gt_of_ne (fun e => q (hν e) : ν g ≠ ν g') with h | h
      · exact .single ⟨⟨(g, g'), h, ⟨a, a1⟩, d⟩, .inl ⟨rfl, rfl⟩⟩
      · exact .single ⟨⟨(g', g), h, ⟨a, a1⟩, d.symm⟩, .inr ⟨rfl, rfl⟩⟩
  have path : ∀ {Z Z'}, Relation.ReflTransGen (Rs x (D + 1) Set.univ) Z Z' → ∀ (c : Ch x (D + 1) Z) (c' : Ch x (D + 1) Z'),
      Relation.ReflTransGen (fun v w => ∃ l : L, (v = l.1.1 ∧ w = l.1.2) ∨ (v = l.1.2 ∧ w = l.1.1)) (⟨_, mk_flag hr c⟩ : Flg x D) ⟨_, mk_flag hr c'⟩ := fun {Z Z'} p => by
    induction p with
    | refl => exact fun _ _ => .refl
    | tail _ h ih => exact fun c c' => (ih c h.1).trans (st1 h.1 c' h.2.2.2.2)
  have self : ∀ g : Flg x D, (⟨_, mk_flag hr g.2.1⟩ : Flg x D) = g := fun g => Flg.eq h0 fun i hi => mkD g.2.1 _ (by omega)
  obtain ⟨g0⟩ := flag_ne hr h0
  refine ⟨L, Lf, ⟨ed g0 ⟨0, hD0⟩⟩,
    { Hv := Hv
      e0 := fun l => l.1.1
      e1 := fun l => l.1.2
      tri := fun l i => Hv l.1.1 ((al l).castSucc.succAbove i)
      ed := ed
      q := fun _ a i => a.castSucc.succAbove i
      Zn := fun n b => Sum.elim (fun τ : Fcs x D => b ∈ τ.1) (fun _ => False) n
      qt := ?_
      qi := fun _ a => Fin.succAbove_right_injective
      qa := fun _ a i => Fin.succAbove_ne _ _
      hv := fun v m m' h => num h
      ends := ?_
      at0 := ?_
      at1 := ?_
      only := only
      inj := ?_
      ne := ?_
      bz := ?_
      cov := ?_
      fi := ?_
      con := ?_ }, fun g m => rfl, fun τ b => Iff.rfl, fun o b => id⟩
  · intro v a i
    show Hv v _ = Hv (ed v a).1.1 ((al (ed v a)).castSucc.succAbove i)
    rw [aled]
    by_cases h : ν v < ν (fl v a)
    · rw [ed1 v a h]
    · rw [ed2 v a h]; exact off (f1 v a) (Fin.succAbove_ne _ _)
  · intro v a
    show v = (ed v a).1.1 ∨ v = (ed v a).1.2
    by_cases h : ν v < ν (fl v a)
    · rw [ed1 v a h]; exact .inl rfl
    · rw [ed2 v a h]; exact .inr rfl
  · intro l
    refine ⟨al l, Subtype.ext ?_⟩
    show (ed l.1.1 (al l)).1 = l.1
    rw [ed1 _ _ (by rw [fl1]; exact l.2.1), fl1]
  · intro l
    refine ⟨al l, Subtype.ext ?_⟩
    show (ed l.1.2 (al l)).1 = l.1
    rw [ed2 _ _ (by rw [fl2]; exact l.2.1.le.not_gt), fl2]
  · intro v w h
    refine Flg.eq h0 fun i hi => ?_
    obtain ⟨m, hm⟩ := h ⟨i, by omega⟩
    obtain rfl := num hm
    exact (fac (m := ⟨i, by omega⟩) hi hm).symm
  · intro l h
    have := l.2.1
    change l.1.1 = l.1.2 at h
    rw [h] at this; exact lt_irrefl _ this
  · intro l b
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (x := Fin.last D) (y := (al l).castSucc) (Fin.castSucc_lt_last _).ne'
    refine ⟨k, ?_⟩
    show ¬ Sum.elim (fun τ : Fcs x D => b ∈ τ.1) (fun _ => False) (Hv l.1.1 ((al l).castSucc.succAbove k))
    rw [hk, lastH]; exact id
  · rintro (τ | o)
    · obtain ⟨Z, c, e⟩ := ch_down h0 _ τ.1 τ.2.1 rfl
      obtain ⟨g, hg⟩ := flag_through hr τ.2.2.2 c
      have t1 := τ.2.2.1; have t2 := τ.2.2.2
      have k : rk x τ.1 - 1 < D := by omega
      refine ⟨g, ⟨rk x τ.1 - 1, by omega⟩, ?_⟩
      simp only [Hv, ite_eq_left k]
      exact congrArg _ (Subtype.ext (by rw [fc_val _ g k, show rk x τ.1 - 1 + 1 = rk x τ.1 by omega, hg _ le_rfl, e]))
    · exact ⟨g0, Fin.last D, lastH g0⟩
  · intro b b' h
    exact h (.inl ⟨{b}, h1 b, (rk_single h0 b).ge, by rw [rk_single h0]; omega⟩) rfl
  · intro v w
    have tp : ∀ g : Flg x D, g.1 (D + 1) = Set.univ := fun g => g.2.2 _ (by omega)
    have := path (conn_ch h0 (D + 1) Set.univ v.1 w.1 v.2.1 w.2.1 (tp v) (tp w)) v.2.1 w.2.1
    rwa [self, self] at this

end

end PT4.Dm.Prm
