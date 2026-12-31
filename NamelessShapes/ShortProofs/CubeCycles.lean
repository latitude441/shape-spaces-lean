/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.NamelessSpaces.FiveSteps

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

Step 4.b of "Projective realization spaces of unlabeled polytopes and equivariant universality": full facets and cycles

=== HAND PROOF
Printed: Section 4, Step 4.b. For each automorphism α of the polytope P there is a g in G such that s(g)⁻¹α maps the sides a_t of the host at v₀ to themselves, in their cyclic order up to a rotation or a reflection, and in the same way the sides b_c of this host, and the cube vertices of this host to themselves.
Earlier facts. (own) A facet of P that contains a side or a cube vertex of a large host is a facet of this host, and all its vertices are vertices of this host. (L3) A facet contains at most two of the sides a_t, and two only if they are consecutive; the same holds for the b_c; it contains at most one of the two cube vertices of each pair. F(t, c, J) is the facet of a valid triple. (L4) For each t at least N/4 - b values c are valid at all levels J, and the same holds with t and c interchanged. Step 4.a: α maps sides to sides and cube vertices to cube vertices.

1. Full facets. Call a facet full if it contains at least four sides and at least r cube vertices. By (own) all its sides and cube vertices are in one host. By (L3) it contains at most two sides of each cycle and at most one cube vertex of each of the r pairs. So all these bounds are equalities, and the full facets are exactly the facets F(t, c, J) of the valid triples. By Step 4.a the image of a full facet under α is full.

2. The join relation. Call two different sides joined if there are at least five different third sides that are together with both of them on a full facet. Two consecutive sides of one cycle are joined: by (L4) they are together on the full facets at N/4 - b ≥ 5 cells, and these cells give five different sides of the other cycle. Take two other sides that are on a common full facet. By (L3) they are a side a_t and a side b_c of one host. Then only the four neighbours of the two sides can be third sides. So they are not joined. The same relation is given by "more than 2^(r+2) common full facets": the five cells have 5 · 2^r common full facets, and a mixed pair has at most 4 · 2^r of them. The relation depends only on full facets and sides, so α keeps it.

3. Cycles. So the join relation makes the set of all sides into cycles, one of length n_A and one of length n_B for each large host. The map α permutes these cycles, and on each cycle it is a rotation or a reflection. Since n_A > n_B, it takes a cycle of sides a_t to such a cycle.

4. The host. A full facet that meets a cycle meets of the other cycles only the second cycle of the same host. The full facets that meet a cycle contain together exactly the cube vertices of this host. Let g be the element for which α takes the cycle of the a_t at v₀ to the cycle at g v₀. Then α takes the second cycle and the cube vertices of the host at v₀ to those of the host at g v₀, and s(g)⁻¹α has the required properties.

=== STATEMENTS
* full_facets_and_cycles_short : the printed Step 4.b. `L.act g` is s(g), and the host at v₀ has the name 1 in G. `Keeps` is the conclusion: the side i goes to the side c + i for all i or to the side c - i for all i, for both cycles, and the set of the cube vertices of the host goes to itself. The `example` compares the statement with that of the library theorem `PL.N2.Ex.Large.full_facets_and_cycles`: they are the same.
* full_iff_valid : part 1. third_ab, five_a, five_b : the numbers of third sides in part 2. join_iff : the two forms of the relation in part 2 are equivalent. cyc_a, cyc_b : part 3. cube_set : part 4.
The setting is a hypothesis, as in the paper: `Host` with `Host.Facts` is a large layout with (L1) to (L8), and `Large` is the polytope P with its large hosts, the action of G and (own). "For large N" is the bound 2^(r+8) (b + 1) ≤ N in `Host.Facts`.
Difference: the printed text calls two sides joined by the number of their common full facets and then names the test with five third sides as equivalent. The proof here uses the test with five third sides from the start; join_iff proves that the two are equivalent.

Reader verdict (each Lean statement was compared with the printed text, without the proofs): `full_facets_and_cycles_short` SAME as Step 4.b, for each polytope with the hypotheses `Large` and `Facts`.
-/

namespace PL.N2.Ex.Large

open PU6 (IsPolytope IsFace IsCombIso)
open PT4Fin (IsFacet)
open scoped Classical

variable {r : ℕ} {G W : Type} [Group G] {H : Host r} {P : W → Fin (r + 4) → ℝ} {b : ℕ} (L : Large H G W P b)

/-! ### The full facets are the facets `F(t, c, J)` of the valid triples: equality in both side bounds and in every cube pair bound -/

section
variable {L}

/-- a point of a polygon is on at most two sides, and on two only at a vertex -/
theorem sides_le_two {n : ℕ} [NeZero n] {x : Fin n → ℝ} (hx : StrictMono x) (hn : 3 ≤ n) {p : ℝ × ℝ} (hp : p ∈ Pg x) :
    {i | sd x i p = 0}.ncard ≤ 2 ∧ ((∃ k, p = vt x k) ∨ {i | sd x i p = 0}.ncard ≤ 1) := by
  by_cases h : ∃ k, p = vt x k
  · refine ⟨?_, Or.inl h⟩
    obtain ⟨k, rfl⟩ := h
    have : {i | sd x i (vt x k) = 0} ⊆ {k, k - 1} := fun i hi => by
      rcases (sd_vt_zero hx hn _ _).1 hi with q | q
      · exact Or.inl q.symm
      · exact Or.inr (by rw [Set.mem_singleton_iff, q, add_sub_cancel_right])
    exact (Set.ncard_le_ncard this (Set.toFinite _)).trans ((Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton]))
  · have : {i | sd x i p = 0}.ncard ≤ 1 := by
      rw [Set.ncard_le_one (Set.toFinite _)]
      intro i hi j hj
      by_contra q
      exact h (two_sides hx hn q hp hi hj)
    exact ⟨this.trans one_le_two, Or.inr this⟩

theorem pred_ne_self {n : ℕ} [NeZero n] (hn : 3 ≤ n) (x : Fin n) : x ≠ x - 1 := fun q =>
  one_ne hn (by have : x - x + 1 = x - 1 - x + 1 := congrArg (fun u => u - x + 1) q; rw [sub_self, zero_add] at this; rw [this]; abel)

/-- the facet of a valid triple is full -/
theorem valid_full [Finite W] (g : G) {x z J} (h : H.valid x z J) : L.Full (L.Fq g (H.pt x z J)) := by
  refine ⟨fac_pt g h, ?_, ?_⟩
  · have k1 := pred_ne_self Host.hA x
    have k2 := pred_ne_self Host.hB z
    refine le_trans (by decide) (Host.le_ncard (Finset.univ : Finset (Bool × Bool)) _ (fun p => L.lg (g, if p.1 then (if p.2 then .a x else .a (x - 1)) else (if p.2 then .b z else .b (z - 1)))) ?_ ?_)
    · rintro ⟨_ | _, _ | _⟩ -
      · exact ⟨mem_Fq.2 ⟨rfl, Host.b_pt.2 (Or.inr (by abel))⟩, g, .b (z - 1), trivial, rfl⟩
      · exact ⟨mem_Fq.2 ⟨rfl, Host.b_pt.2 (Or.inl rfl)⟩, g, .b z, trivial, rfl⟩
      · exact ⟨mem_Fq.2 ⟨rfl, Host.a_pt.2 (Or.inr (by abel))⟩, g, .a (x - 1), trivial, rfl⟩
      · exact ⟨mem_Fq.2 ⟨rfl, Host.a_pt.2 (Or.inl rfl)⟩, g, .a x, trivial, rfl⟩
    · intro p _ q _ h
      have h := congrArg Prod.snd (L.inj h)
      rcases p with ⟨_ | _, _ | _⟩ <;> rcases q with ⟨_ | _, _ | _⟩ <;> simp at h ⊢
      all_goals first
        | exact k1 h
        | exact k1 h.symm
        | exact k2 h
        | exact k2 h.symm
        | exact absurd h (by have := Host.hA (H := H); omega)
        | exact absurd h (by have := Host.hB (H := H); omega)
  · refine le_trans (by rw [Finset.card_univ, Fintype.card_fin]) (Host.le_ncard (Finset.univ : Finset (Fin r)) _ (fun i => L.lg (g, .c i (!decide (i ∈ J)))) (fun i _ => ?_) fun i _ j _ h => ?_)
    · refine ⟨mem_Fq.2 ⟨rfl, ?_⟩, g, .c i (!decide (i ∈ J)), trivial, rfl⟩
      by_cases q : i ∈ J
      · simp only [q, decide_true, Bool.not_true]; exact Host.cf_pt.2 q
      · simp only [q, decide_false, Bool.not_false]; exact Host.ct_pt.2 q
    · have h := congrArg Prod.snd (L.inj h)
      exact (Host.U.c.inj h).1

/-- the full facets are the facets of the valid triples -/
theorem full_iff_valid [Finite W] (F : Set W) : L.Full F ↔ ∃ g x z J, H.valid x z J ∧ F = L.Fq g (H.pt x z J) := by
  constructor
  swap
  · rintro ⟨g, x, z, J, h, rfl⟩; exact valid_full g h
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨w, hw, g, u, hu, rfl⟩ : ({w | w ∈ F ∧ L.Side w}).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨q, hq, e0⟩ := L.own F h1 g u (Or.inl hu) hw
    obtain rfl : F = L.Fq g q := e0
    have qQ := (mem_extremePoints_iff_left.1 hq).1
    have c1 := sides_le_two H.mono Host.hA (p := q.1.1) fun i => qQ (.a i)
    have c2 := sides_le_two Host.zs_mono Host.hB (p := q.1.2) fun i => qQ (.b i)
    have le : {w | w ∈ L.Fq g q ∧ L.Side w}.ncard ≤ {i | sd H.xs i q.1.1 = 0}.ncard + {i | sd H.zs i q.1.2 = 0}.ncard := by
      have sub : {w | w ∈ L.Fq g q ∧ L.Side w} ⊆ (fun i => L.lg (g, .a i)) '' {i | sd H.xs i q.1.1 = 0} ∪ (fun i => L.lg (g, .b i)) '' {i | sd H.zs i q.1.2 = 0} := by
        rintro _ ⟨k1, g', u', hu', rfl⟩
        obtain ⟨rfl, k2⟩ := mem_Fq.1 k1
        rcases u' with i | j | ⟨i, t⟩ | k | k
        · exact Or.inl ⟨i, k2, rfl⟩
        · exact Or.inr ⟨j, k2, rfl⟩
        all_goals exact absurd hu' id
      exact (Set.ncard_le_ncard sub (Set.toFinite _)).trans ((Set.ncard_union_le _ _).trans (add_le_add (Set.ncard_image_le (Set.toFinite _)) (Set.ncard_image_le (Set.toFinite _))))
    have h2 := h2.trans le
    obtain ⟨x, hx⟩ := c1.2.resolve_right (by have := c2.1; omega)
    obtain ⟨z, hz⟩ := c2.2.resolve_right (by have := c1.1; omega)
    have cu := (Host.ncard_le (γ := {i : Fin r // q.2 i = 0 ∨ q.2 i = 1}) {w | w ∈ L.Fq g q ∧ L.Cube w} (fun w i => w ∈ L.Fq g q ∧ ∃ t, w = L.lg (g, .c i.1 t)) (by
      rintro _ ⟨k1, g', u', hu', rfl⟩
      obtain ⟨rfl, k2⟩ := mem_Fq.1 k1
      rcases u' with i | j | ⟨i, _ | _⟩ | k | k
      · exact absurd hu' id
      · exact absurd hu' id
      · exact ⟨⟨i, Or.inr (sub_eq_zero.1 k2).symm⟩, k1, _, rfl⟩
      · exact ⟨⟨i, Or.inl k2⟩, k1, _, rfl⟩
      all_goals exact absurd hu' id) (by
      rintro s - t - i ⟨a1, t1, rfl⟩ ⟨a2, t2, rfl⟩
      have b1 := (mem_Fq.1 a1).2
      have b2 := (mem_Fq.1 a2).2
      rcases t1 with _ | _ <;> rcases t2 with _ | _
      · rfl
      · exfalso; have b1 : 1 - q.2 i.1 = 0 := b1; have b2 : q.2 i.1 = 0 := b2; linarith
      · exfalso; have b1 : q.2 i.1 = 0 := b1; have b2 : 1 - q.2 i.1 = 0 := b2; linarith
      · rfl)).2
    have all : ∀ i, q.2 i = 0 ∨ q.2 i = 1 := by
      by_contra h
      push Not at h
      obtain ⟨i, hi⟩ := h
      have := Fintype.card_subtype_lt (p := fun i => q.2 i = 0 ∨ q.2 i = 1) (x := i) (by rintro (q | q); exacts [hi.1 q, hi.2 q])
      rw [Fintype.card_fin] at this
      omega
    have e : q = H.pt x z (Finset.univ.filter fun i => q.2 i = 1) := by
      refine Prod.ext (Prod.ext hx hz) (funext fun i => ?_)
      show q.2 i = if i ∈ _ then 1 else 0
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with h
      · exact h
      · exact (all i).resolve_right h
    exact ⟨g, x, z, _, show _ ∈ H.Q by rw [← e]; exact qQ, by rw [← e]⟩

/-- an induction along a cycle -/
theorem cycle_ind {n : ℕ} [NeZero n] (hn : 3 ≤ n) {p : Fin n → Prop} (h0 : p 0) (hs : ∀ i, p i → p (i + 1)) : ∀ i, p i := by
  have : ∀ (k : ℕ) (i : Fin n), i.val = k → p i := by
    intro k
    induction k with
    | zero => intro i hi; rwa [show i = 0 from Fin.ext (by simpa using hi)]
    | succ k ih =>
      intro i hi
      have e : i - 1 + 1 = i := by abel
      have := succ_val (i := i - 1) (by rw [e]; rintro rfl; simp at hi) hn
      rw [e] at this
      rw [← e]
      exact hs _ (ih _ (by omega))
  exact fun i => this _ i rfl

/-- an injective map of a cycle that keeps neighbours is a rotation or a reflection -/
theorem cycle_rot {n : ℕ} [NeZero n] (hn : 3 ≤ n) {π : Fin n → Fin n} (inj : Function.Injective π) (h : ∀ i, π (i + 1) = π i + 1 ∨ π (i + 1) = π i - 1) :
    ∃ c, (∀ i, π i = c + i) ∨ ∀ i, π i = c - i := by
  have no : ∀ i, π (i + 1 + 1) ≠ π i := fun i q => two_ne hn (by have := inj q; rw [add_assoc] at this; simpa using this)
  refine ⟨π 0, ?_⟩
  rcases h 0 with q | q
  · left
    have st : ∀ i, π (i + 1) = π i + 1 := cycle_ind hn q fun i hi => by
      rcases h (i + 1) with r | r
      · exact r
      · exact absurd (by rw [r, hi, add_sub_cancel_right]) (no i)
    exact cycle_ind hn (by rw [add_zero]) fun i hi => by rw [st, hi, add_assoc]
  · right
    have st : ∀ i, π (i + 1) = π i - 1 := cycle_ind hn q fun i hi => by
      rcases h (i + 1) with r | r
      · exact absurd (by rw [r, hi, sub_add_cancel]) (no i)
      · exact r
    exact cycle_ind hn (by rw [sub_zero]) fun i hi => by rw [st, hi]; abel

end

section
variable [Finite W] (F : H.Facts b)
include F

/-- the two kinds of vertices are kept, so fullness is kept -/
theorem full_image {α : Equiv.Perm W} (hα : IsCombIso P P α) (T : Set W) : L.Full (α '' T) ↔ L.Full T := by
  have e : ∀ p : W → Prop, (∀ w, p (α w) ↔ p w) → {w | w ∈ α '' T ∧ p w}.ncard = {w | w ∈ T ∧ p w}.ncard := fun p hp => by
    rw [← Set.ncard_image_of_injective {w | w ∈ T ∧ p w} α.injective]
    congr 1; ext w; constructor
    · rintro ⟨⟨v, hv, rfl⟩, h⟩; exact ⟨v, ⟨hv, (hp v).1 h⟩, rfl⟩
    · rintro ⟨v, ⟨hv, h⟩, rfl⟩; exact ⟨⟨v, hv, rfl⟩, (hp v).2 h⟩
  unfold Full
  rw [facet_iff hα, e _ (side_aut L F hα), e _ (cube_aut L F hα)]

omit [Finite W] in
/-- `N/4 - b` cells are more than `2^(r+2)` cells -/
theorem many_cells {c : ℕ} (h : H.N ≤ 4 * (c + b)) : 2 ^ (r + 2) < c := by
  have B1 := big1 F
  have p : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  rw [pow_add]
  nlinarith

omit L [Finite W] in
/-- each column has a cell that occurs at all levels -/
theorem column_all (x : Fin H.nA) : ∃ z, ∀ J, H.valid x z J := by
  have := many_cells F (F.col x)
  obtain ⟨z, hz⟩ := Finset.card_pos.1 (lt_of_le_of_lt (Nat.zero_le _) this)
  exact ⟨z, (Finset.mem_filter.1 hz).2⟩

end

/-- at most four cells of `2^r` levels for a mixed pair -/
theorem mixed_share [Finite W] (g g' : G) (i : Fin H.nA) (j : Fin H.nB) (T : Set (Set W)) (hT : ∀ F ∈ T, L.Full F ∧ L.lg (g, .a i) ∈ F ∧ L.lg (g', .b j) ∈ F) : T.ncard ≤ 2 ^ (r + 2) := by
  have := (Host.ncard_le (γ := (Bool × Bool) × Finset (Fin r)) T (fun F c => F = L.Fq g (H.pt (if c.1.1 then i else i + 1) (if c.1.2 then j else j + 1) c.2)) (fun F hF => by
    obtain ⟨h1, h2, h3⟩ := hT F hF
    obtain ⟨g'', x, z, J, -, rfl⟩ := (full_iff_valid F).1 h1
    obtain ⟨rfl, k1⟩ := mem_Fq.1 h2
    have k2 := (mem_Fq.1 h3).2
    rcases Host.a_pt.1 k1 with rfl | rfl <;> rcases Host.b_pt.1 k2 with rfl | rfl
    exacts [⟨((true, true), J), rfl⟩, ⟨((true, false), J), rfl⟩, ⟨((false, true), J), rfl⟩, ⟨((false, false), J), rfl⟩]) (fun _ _ _ _ c h1 h2 => h1.trans h2.symm)).2
  refine this.trans (le_of_eq ?_)
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_finset, Fintype.card_fin]
  ring

theorem joined_a [Finite W] {g : G} {i : Fin H.nA} {w : W} (hw : L.Side w) (ne : w ≠ L.lg (g, .a i)) (h : 2 ^ (r + 2) < L.share (L.lg (g, .a i)) w) : ∃ j, w = L.lg (g, .a j) ∧ (j = i + 1 ∨ j = i - 1) := by
  obtain ⟨g', u, hu, rfl⟩ := hw
  obtain ⟨T, h1, h2, h3⟩ : {F | L.Full F ∧ L.lg (g, .a i) ∈ F ∧ L.lg (g', u) ∈ F}.Nonempty := Set.nonempty_of_ncard_ne_zero (lt_of_le_of_lt (Nat.zero_le _) h).ne'
  obtain ⟨g'', x, z, J, -, rfl⟩ := (full_iff_valid T).1 h1
  obtain ⟨rfl, k1⟩ := mem_Fq.1 h2
  obtain ⟨rfl, k2⟩ := mem_Fq.1 h3
  rcases u with j | j | ⟨j, t⟩ | k | k
  · refine ⟨j, rfl, ?_⟩
    rcases Host.a_pt.1 k1 with q | q <;> rcases Host.a_pt.1 k2 with s | s
    · exact absurd (by rw [← q, ← s]) ne
    · right; rw [← q, s, add_sub_cancel_right]
    · left; rw [← q, s]
    · exact absurd (by rw [add_right_cancel (q.symm.trans s)]) ne
  · exact absurd (mixed_share L g' g' i j {F | L.Full F ∧ L.lg (g', .a i) ∈ F ∧ L.lg (g', .b j) ∈ F} fun _ h => h) (not_le.2 h)
  all_goals exact absurd hu id

theorem joined_b [Finite W] {g : G} {i : Fin H.nB} {w : W} (hw : L.Side w) (ne : w ≠ L.lg (g, .b i)) (h : 2 ^ (r + 2) < L.share (L.lg (g, .b i)) w) : ∃ j, w = L.lg (g, .b j) ∧ (j = i + 1 ∨ j = i - 1) := by
  obtain ⟨g', u, hu, rfl⟩ := hw
  obtain ⟨T, h1, h2, h3⟩ : {F | L.Full F ∧ L.lg (g, .b i) ∈ F ∧ L.lg (g', u) ∈ F}.Nonempty := Set.nonempty_of_ncard_ne_zero (lt_of_le_of_lt (Nat.zero_le _) h).ne'
  obtain ⟨g'', x, z, J, -, rfl⟩ := (full_iff_valid T).1 h1
  obtain ⟨rfl, k1⟩ := mem_Fq.1 h2
  obtain ⟨rfl, k2⟩ := mem_Fq.1 h3
  rcases u with j | j | ⟨j, t⟩ | k | k
  · exact absurd (mixed_share L g' g' j i {F | L.Full F ∧ L.lg (g', .b i) ∈ F ∧ L.lg (g', .a j) ∈ F} fun _ h => ⟨h.1, h.2.2, h.2.1⟩) (not_le.2 h)
  · refine ⟨j, rfl, ?_⟩
    rcases Host.b_pt.1 k1 with q | q <;> rcases Host.b_pt.1 k2 with s | s
    · exact absurd (by rw [← q, ← s]) ne
    · right; rw [← q, s, add_sub_cancel_right]
    · left; rw [← q, s]
    · exact absurd (by rw [add_right_cancel (q.symm.trans s)]) ne
  all_goals exact absurd hu id

/-! ### Third sides -/

/-- the third sides on the common full facets of two sides -/
def third (w w' : W) : Set W := {t | L.Side t ∧ t ≠ w ∧ t ≠ w' ∧ ∃ T, L.Full T ∧ w ∈ T ∧ w' ∈ T ∧ t ∈ T}

theorem third_comm (w w' : W) : L.third w w' = L.third w' w := Set.ext fun t =>
  ⟨fun ⟨a, b, c, T, d, e, f, g⟩ => ⟨a, c, b, T, d, f, e, g⟩, fun ⟨a, b, c, T, d, e, f, g⟩ => ⟨a, c, b, T, d, f, e, g⟩⟩

/-- a side of A and a side of B in one host: only the four cyclic neighbours are third sides -/
theorem third_ab [Finite W] (g g' : G) (i : Fin H.nA) (j : Fin H.nB) : (L.third (L.lg (g, .a i)) (L.lg (g', .b j))).ncard ≤ 4 := by
  have sub : L.third (L.lg (g, .a i)) (L.lg (g', .b j)) ⊆ {L.lg (g, .a (i + 1)), L.lg (g, .a (i - 1)), L.lg (g, .b (j + 1)), L.lg (g, .b (j - 1))} := by
    rintro _ ⟨⟨g1, u, hu, rfl⟩, n1, n2, T, h1, h2, h3, h4⟩
    obtain ⟨g2, x, z, J, -, rfl⟩ := (full_iff_valid T).1 h1
    obtain ⟨rfl, k1⟩ := mem_Fq.1 h2
    obtain ⟨rfl, k2⟩ := mem_Fq.1 h3
    obtain ⟨rfl, k3⟩ := mem_Fq.1 h4
    rcases u with k | k | ⟨k, t⟩ | k | k
    · rcases Host.a_pt.1 k1 with q | q <;> rcases Host.a_pt.1 k3 with s | s
      · exact absurd (by rw [← q, ← s]) n1
      · right; left; rw [← q, s, add_sub_cancel_right]
      · left; rw [← q, s]
      · exact absurd (by rw [add_right_cancel (q.symm.trans s)]) n1
    · rcases Host.b_pt.1 k2 with q | q <;> rcases Host.b_pt.1 k3 with s | s
      · exact absurd (by rw [← q, ← s]) n2
      · right; right; right; rw [Set.mem_singleton_iff, ← q, s, add_sub_cancel_right]
      · right; right; left; rw [← q, s]
      · exact absurd (by rw [add_right_cancel (q.symm.trans s)]) n2
    all_goals exact absurd hu id
  refine (Set.ncard_le_ncard sub (Set.toFinite _)).trans ?_
  have h1 := Set.ncard_insert_le (L.lg (g, .a (i + 1))) {L.lg (g, .a (i - 1)), L.lg (g, .b (j + 1)), L.lg (g, .b (j - 1))}
  have h2 := Set.ncard_insert_le (L.lg (g, .a (i - 1))) {L.lg (g, .b (j + 1)), L.lg (g, .b (j - 1))}
  have h3 := Set.ncard_insert_le (L.lg (g, .b (j + 1))) {L.lg (g, .b (j - 1))}
  rw [Set.ncard_singleton] at h3
  omega

theorem near_a' [Finite W] {g : G} {i : Fin H.nA} {w : W} (hw : L.Side w) (ne : w ≠ L.lg (g, .a i)) (h : 5 ≤ (L.third (L.lg (g, .a i)) w).ncard) : ∃ j, w = L.lg (g, .a j) ∧ (j = i + 1 ∨ j = i - 1) := by
  obtain ⟨t, -, -, -, T, h1, h2, h3, -⟩ := Set.nonempty_of_ncard_ne_zero (show (L.third (L.lg (g, .a i)) w).ncard ≠ 0 by omega)
  obtain ⟨g', u, hu, rfl⟩ := hw
  obtain ⟨g'', x, z, J, -, rfl⟩ := (full_iff_valid T).1 h1
  obtain ⟨rfl, k1⟩ := mem_Fq.1 h2
  obtain ⟨rfl, k2⟩ := mem_Fq.1 h3
  rcases u with j | j | ⟨j, t⟩ | k | k
  · refine ⟨j, rfl, ?_⟩
    rcases Host.a_pt.1 k1 with q | q <;> rcases Host.a_pt.1 k2 with s | s
    · exact absurd (by rw [← q, ← s]) ne
    · right; rw [← q, s, add_sub_cancel_right]
    · left; rw [← q, s]
    · exact absurd (by rw [add_right_cancel (q.symm.trans s)]) ne
  · have := third_ab L g' g' i j; omega
  all_goals exact absurd hu id

theorem near_b' [Finite W] {g : G} {i : Fin H.nB} {w : W} (hw : L.Side w) (ne : w ≠ L.lg (g, .b i)) (h : 5 ≤ (L.third (L.lg (g, .b i)) w).ncard) : ∃ j, w = L.lg (g, .b j) ∧ (j = i + 1 ∨ j = i - 1) := by
  obtain ⟨t, -, -, -, T, h1, h2, h3, -⟩ := Set.nonempty_of_ncard_ne_zero (show (L.third (L.lg (g, .b i)) w).ncard ≠ 0 by omega)
  obtain ⟨g', u, hu, rfl⟩ := hw
  obtain ⟨g'', x, z, J, -, rfl⟩ := (full_iff_valid T).1 h1
  obtain ⟨rfl, k1⟩ := mem_Fq.1 h2
  obtain ⟨rfl, k2⟩ := mem_Fq.1 h3
  rcases u with j | j | ⟨j, t⟩ | k | k
  · have := third_ab L g' g' j i; rw [third_comm] at this; omega
  · refine ⟨j, rfl, ?_⟩
    rcases Host.b_pt.1 k1 with q | q <;> rcases Host.b_pt.1 k2 with s | s
    · exact absurd (by rw [← q, ← s]) ne
    · right; rw [← q, s, add_sub_cancel_right]
    · left; rw [← q, s]
    · exact absurd (by rw [add_right_cancel (q.symm.trans s)]) ne
  all_goals exact absurd hu id

section
variable [Finite W] (F : H.Facts b)
include F

omit [Finite W] in
/-- there are more than four cells of a column, or of a row, that occur at all levels -/
theorem five_cells {c : ℕ} (h : H.N ≤ 4 * (c + b)) : 5 ≤ c := by
  have h1 := many_cells F h
  have h2 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  rw [pow_add] at h1; omega

/-- consecutive sides have five distinct third sides, indexed by the varying coordinate -/
theorem five_a (g : G) (i : Fin H.nA) : 5 ≤ (L.third (L.lg (g, .a i)) (L.lg (g, .a (i + 1)))).ncard := by
  refine (five_cells F (F.col (i + 1))).trans (Host.le_ncard _ _ (fun z => L.lg (g, .b z)) (fun z hz => ?_) fun z _ z' _ h => Host.U.b.inj (lg_u L h).2)
  exact ⟨⟨g, .b z, trivial, rfl⟩, fun e => (by have := (lg_u L e).2; cases this), fun e => (by have := (lg_u L e).2; cases this), _, valid_full g ((Finset.mem_filter.1 hz).2 ∅),
    mem_Fq.2 ⟨rfl, Host.a_pt.2 (Or.inr rfl)⟩, mem_Fq.2 ⟨rfl, Host.a_pt.2 (Or.inl rfl)⟩, mem_Fq.2 ⟨rfl, Host.b_pt.2 (Or.inl rfl)⟩⟩

theorem five_b (g : G) (i : Fin H.nB) : 5 ≤ (L.third (L.lg (g, .b i)) (L.lg (g, .b (i + 1)))).ncard := by
  refine (five_cells F (F.row (i + 1))).trans (Host.le_ncard _ _ (fun x => L.lg (g, .a x)) (fun z hz => ?_) fun z _ z' _ h => Host.U.a.inj (lg_u L h).2)
  exact ⟨⟨g, .a z, trivial, rfl⟩, fun e => (by have := (lg_u L e).2; cases this), fun e => (by have := (lg_u L e).2; cases this), _, valid_full g ((Finset.mem_filter.1 hz).2 ∅),
    mem_Fq.2 ⟨rfl, Host.b_pt.2 (Or.inr rfl)⟩, mem_Fq.2 ⟨rfl, Host.b_pt.2 (Or.inl rfl)⟩, mem_Fq.2 ⟨rfl, Host.a_pt.2 (Or.inl rfl)⟩⟩

/-- the two forms of the join: more than 2^(r+2) common full facets, or five distinct third sides -/
theorem join_iff {w w' : W} (hw : L.Side w) (hw' : L.Side w') (ne : w' ≠ w) : 2 ^ (r + 2) < L.share w w' ↔ 5 ≤ (L.third w w').ncard := by
  have cs : ∀ x y, L.share x y = L.share y x := fun x y => by unfold share; congr 1; ext T; exact ⟨fun h => ⟨h.1, h.2.2, h.2.1⟩, fun h => ⟨h.1, h.2.2, h.2.1⟩⟩
  have lev : 2 ^ (r + 2) < 5 * 2 ^ r := by
    have : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    rw [pow_add]; omega
  -- 5 · 2^r common full facets of consecutive sides: five cells at all levels
  have sa : ∀ g (i : Fin H.nA), 2 ^ (r + 2) < L.share (L.lg (g, .a i)) (L.lg (g, .a (i + 1))) := fun g i => by
    refine lev.trans_le ((Nat.mul_le_mul_right _ (five_cells F (F.col (i + 1)))).trans ?_)
    have e : (Finset.univ.filter fun z => ∀ J, H.valid (i + 1) z J).card * 2 ^ r = ((Finset.univ.filter fun z => ∀ J, H.valid (i + 1) z J) ×ˢ (Finset.univ : Finset (Finset (Fin r)))).card := by
      rw [Finset.card_product]; simp
    rw [e]
    refine Host.le_ncard _ _ (fun p => L.Fq g (H.pt (i + 1) p.1 p.2)) (fun p hp => ?_) fun p _ p' _ h => Prod.ext (Fq_inj h).2.2.1 (Fq_inj h).2.2.2
    exact ⟨valid_full g ((Finset.mem_filter.1 (Finset.mem_product.1 hp).1).2 _), mem_Fq.2 ⟨rfl, Host.a_pt.2 (Or.inr rfl)⟩, mem_Fq.2 ⟨rfl, Host.a_pt.2 (Or.inl rfl)⟩⟩
  have sb : ∀ g (i : Fin H.nB), 2 ^ (r + 2) < L.share (L.lg (g, .b i)) (L.lg (g, .b (i + 1))) := fun g i => by
    refine lev.trans_le ((Nat.mul_le_mul_right _ (five_cells F (F.row (i + 1)))).trans ?_)
    have e : (Finset.univ.filter fun x => ∀ J, H.valid x (i + 1) J).card * 2 ^ r = ((Finset.univ.filter fun x => ∀ J, H.valid x (i + 1) J) ×ˢ (Finset.univ : Finset (Finset (Fin r)))).card := by
      rw [Finset.card_product]; simp
    rw [e]
    refine Host.le_ncard _ _ (fun p => L.Fq g (H.pt p.1 (i + 1) p.2)) (fun p hp => ?_) fun p _ p' _ h => Prod.ext (Fq_inj h).2.1 (Fq_inj h).2.2.2
    exact ⟨valid_full g ((Finset.mem_filter.1 (Finset.mem_product.1 hp).1).2 _), mem_Fq.2 ⟨rfl, Host.b_pt.2 (Or.inr rfl)⟩, mem_Fq.2 ⟨rfl, Host.b_pt.2 (Or.inl rfl)⟩⟩
  obtain ⟨g, u, hu, rfl⟩ := hw
  rcases u with i | i | ⟨i, t⟩ | k | k
  · constructor
    · intro h
      obtain ⟨j, rfl, rfl | rfl⟩ := joined_a L hw' ne h
      · exact five_a L F g i
      · have := five_a L F g (i - 1); rwa [sub_add_cancel, third_comm] at this
    · intro h
      obtain ⟨j, rfl, rfl | rfl⟩ := near_a' L hw' ne h
      · exact sa g i
      · have := sa g (i - 1); rwa [sub_add_cancel, cs] at this
  · constructor
    · intro h
      obtain ⟨j, rfl, rfl | rfl⟩ := joined_b L hw' ne h
      · exact five_b L F g i
      · have := five_b L F g (i - 1); rwa [sub_add_cancel, third_comm] at this
    · intro h
      obtain ⟨j, rfl, rfl | rfl⟩ := near_b' L hw' ne h
      · exact sb g i
      · have := sb g (i - 1); rwa [sub_add_cancel, cs] at this
  all_goals exact absurd hu id

theorem third_aut {α : Equiv.Perm W} (hα : IsCombIso P P α) (w w' : W) : (L.third (α w) (α w')).ncard = (L.third w w').ncard := by
  rw [← Set.ncard_image_of_injective (L.third w w') α.injective]
  congr 1
  ext t
  constructor
  · rintro ⟨h1, h2, h3, T, h4, h5, h6, h7⟩
    have e := Set.image_preimage_eq T α.surjective
    have et := α.apply_symm_apply t
    refine ⟨α.symm t, ⟨(side_aut L F hα _).1 (by rwa [et]), fun q => h2 (by rw [← q, et]), fun q => h3 (by rw [← q, et]), α ⁻¹' T, (full_image L F hα _).1 (by rwa [e]), h5, h6, ?_⟩, et⟩
    show α (α.symm t) ∈ T; rwa [et]
  · rintro ⟨t, ⟨h1, h2, h3, T, h4, h5, h6, h7⟩, rfl⟩
    exact ⟨(side_aut L F hα _).2 h1, fun q => h2 (α.injective q), fun q => h3 (α.injective q), α '' T, (full_image L F hα _).2 h4, ⟨w, h5, rfl⟩, ⟨w', h6, rfl⟩, ⟨t, h7, rfl⟩⟩

/-- α carries a cycle of joined sides into one cycle and keeps the joins -/
theorem walk' {α : Equiv.Perm W} (hα : IsCombIso P P α) {n n' : ℕ} [NeZero n] [NeZero n'] (hn : 3 ≤ n) {c : Fin n → W} {c' : Fin n' → W} (ci : Function.Injective c) (ci' : Function.Injective c') (cs : ∀ i, L.Side (c i))
    (h1 : ∀ i, 5 ≤ (L.third (c i) (c (i + 1))).ncard) (h2 : ∀ j w, L.Side w → w ≠ c' j → 5 ≤ (L.third (c' j) w).ncard → ∃ j', w = c' j' ∧ (j' = j + 1 ∨ j' = j - 1)) {j0 : Fin n'} (h0 : α (c 0) = c' j0) :
    ∃ π : Fin n → Fin n', Function.Injective π ∧ (∀ i, α (c i) = c' (π i)) ∧ ∀ i, π (i + 1) = π i + 1 ∨ π (i + 1) = π i - 1 := by
  have st : ∀ i j, α (c i) = c' j → ∃ j', α (c (i + 1)) = c' j' ∧ (j' = j + 1 ∨ j' = j - 1) := fun i j e => by
    refine h2 j _ ((side_aut L F hα _).2 (cs _)) (fun q => ?_) ?_
    · have := ci (α.injective (q.trans e.symm)); exact one_ne hn (by simpa using this)
    · rw [← e, third_aut L F hα]; exact h1 i
  have ex : ∀ i, ∃ j, α (c i) = c' j := cycle_ind hn ⟨j0, h0⟩ fun i ⟨j, e⟩ => by obtain ⟨j', e', -⟩ := st i j e; exact ⟨j', e'⟩
  choose π hπ using ex
  refine ⟨π, fun i i' h => ci (α.injective (by rw [hπ, hπ, h])), hπ, fun i => ?_⟩
  obtain ⟨j', e', h⟩ := st i _ (hπ i)
  rwa [← ci' ((hπ _).symm.trans e')] at h

omit [Finite W] F in
theorem ia (g : G) : Function.Injective fun i : Fin H.nA => L.lg (g, .a i) := fun i j h => Host.U.a.inj (lg_u L h).2
omit [Finite W] F in
theorem ib (g : G) : Function.Injective fun i : Fin H.nB => L.lg (g, .b i) := fun i j h => Host.U.b.inj (lg_u L h).2

/-- the type A of a cycle is kept, since n_A > n_B -/
theorem cyc_a {α : Equiv.Perm W} (hα : IsCombIso P P α) (g : G) : ∃ g', ∃ π : Fin H.nA → Fin H.nA, Function.Injective π ∧ (∀ i, α (L.lg (g, .a i)) = L.lg (g', .a (π i))) ∧ ∀ i, π (i + 1) = π i + 1 ∨ π (i + 1) = π i - 1 := by
  obtain ⟨g', u, hu, e⟩ := (side_aut L F hα (L.lg (g, .a 0))).2 ⟨g, .a 0, trivial, rfl⟩
  rcases u with j | j | ⟨j, t⟩ | k | k
  · exact ⟨g', walk' L F hα Host.hA (ia L g) (ia L g') (fun i => ⟨g, .a i, trivial, rfl⟩) (five_a L F g) (fun j w => near_a' L) e⟩
  · exfalso
    obtain ⟨π, inj, -⟩ := walk' L F hα Host.hA (ia L g) (ib L g') (fun i => ⟨g, .a i, trivial, rfl⟩) (five_a L F g) (fun j w => near_b' L) e
    have := Fintype.card_le_of_injective π inj
    rw [Fintype.card_fin, Fintype.card_fin] at this
    have f1 := H.f1
    have : H.N + 101 + H.f ≤ H.N + 101 := this
    omega
  all_goals exact absurd hu id

theorem cyc_b {α : Equiv.Perm W} (hα : IsCombIso P P α) (g : G) : ∃ g', ∃ π : Fin H.nB → Fin H.nB, Function.Injective π ∧ (∀ i, α (L.lg (g, .b i)) = L.lg (g', .b (π i))) ∧ ∀ i, π (i + 1) = π i + 1 ∨ π (i + 1) = π i - 1 := by
  obtain ⟨g', u, hu, e⟩ := (side_aut L F hα (L.lg (g, .b 0))).2 ⟨g, .b 0, trivial, rfl⟩
  rcases u with j | j | ⟨j, t⟩ | k | k
  · exfalso
    obtain ⟨g'', π, -, h, -⟩ := cyc_a L F (comb_symm' hα) g'
    have := h j
    rw [← e, α.symm_apply_apply] at this
    cases (lg_u L this).2
  · exact ⟨g', walk' L F hα Host.hB (ib L g) (ib L g') (fun i => ⟨g, .b i, trivial, rfl⟩) (five_b L F g) (fun j w => near_b' L) e⟩
  all_goals exact absurd hu id

/-- the full facets that meet the a-cycle of the host g contain together exactly the cube vertices of this host -/
theorem cube_set (g : G) : {w | ∃ i t, w = L.lg (g, .c i t)} = {w | L.Cube w ∧ ∃ T i, L.Full T ∧ L.lg (g, .a i) ∈ T ∧ w ∈ T} := by
  ext w
  constructor
  · rintro ⟨i, t, rfl⟩
    obtain ⟨z, hz⟩ := column_all F 0
    obtain ⟨J, hJ⟩ : ∃ J : Finset (Fin r), (.c i t : H.U) ∈ H.zer (H.pt 0 z J) := by
      cases t
      · exact ⟨Finset.univ, Host.cf_pt.2 (Finset.mem_univ i)⟩
      · exact ⟨∅, Host.ct_pt.2 (Finset.notMem_empty i)⟩
    exact ⟨⟨g, .c i t, trivial, rfl⟩, _, 0, valid_full g (hz J), mem_Fq.2 ⟨rfl, Host.a_pt.2 (Or.inl rfl)⟩, mem_Fq.2 ⟨rfl, hJ⟩⟩
  · rintro ⟨⟨g', u, hu, rfl⟩, T, i, h1, h2, h3⟩
    obtain ⟨g'', x, z, J, -, rfl⟩ := (full_iff_valid T).1 h1
    obtain ⟨rfl, -⟩ := mem_Fq.1 h2
    obtain ⟨rfl, -⟩ := mem_Fq.1 h3
    rcases u with j | j | ⟨j, t⟩ | k | k
    · exact absurd hu id
    · exact absurd hu id
    · exact ⟨j, t, rfl⟩
    all_goals exact absurd hu id

/-- **Step 4.b.** -/
theorem full_facets_and_cycles_short {α : Equiv.Perm W} (hα : IsCombIso P P α) : ∃ g, L.Keeps ((L.act g)⁻¹ * α) := by
  obtain ⟨g, π, i1, h1, s1⟩ := cyc_a L F hα 1
  obtain ⟨g', π', i2, h2, s2⟩ := cyc_b L F hα 1
  -- the a-cycle of g meets only its partner on full facets
  obtain rfl : g = g' := by
    obtain ⟨z, hz⟩ := column_all F 0
    obtain ⟨g'', x', z', J', -, e⟩ := (full_iff_valid _).1 ((full_image L F hα _).2 (valid_full 1 (hz ∅)))
    have q1 : L.lg (g, .a (π 0)) ∈ α '' L.Fq 1 (H.pt 0 z ∅) := ⟨_, mem_Fq.2 ⟨rfl, Host.a_pt.2 (Or.inl rfl)⟩, h1 0⟩
    have q2 : L.lg (g', .b (π' z)) ∈ α '' L.Fq 1 (H.pt 0 z ∅) := ⟨_, mem_Fq.2 ⟨rfl, Host.b_pt.2 (Or.inl rfl)⟩, h2 z⟩
    rw [e] at q1 q2
    exact (mem_Fq.1 q1).1.trans (mem_Fq.1 q2).1.symm
  have back : ∀ u, (L.act g)⁻¹ (L.lg (g, u)) = L.lg (1, u) := fun u => by
    rw [Equiv.Perm.inv_eq_iff_eq, L.act_lg, mul_one]
  refine ⟨g, ?_, ?_, ?_⟩
  · obtain ⟨c, hc | hc⟩ := cycle_rot Host.hA i1 s1
    · exact ⟨c, Or.inl fun i => by rw [Equiv.Perm.mul_apply, h1, back, hc]⟩
    · exact ⟨c, Or.inr fun i => by rw [Equiv.Perm.mul_apply, h1, back, hc]⟩
  · obtain ⟨c, hc | hc⟩ := cycle_rot Host.hB i2 s2
    · exact ⟨c, Or.inl fun i => by rw [Equiv.Perm.mul_apply, h2, back, hc]⟩
    · exact ⟨c, Or.inr fun i => by rw [Equiv.Perm.mul_apply, h2, back, hc]⟩
  · -- the cube vertices of the host 1 go onto those of the host g
    have im : α '' {w | ∃ i t, w = L.lg (1, .c i t)} = {w | ∃ i t, w = L.lg (g, .c i t)} := by
      rw [cube_set L F 1, cube_set L F g]
      have sj := Finite.surjective_of_injective i1
      ext w
      constructor
      · rintro ⟨w, ⟨h3, T, i, h4, h5, h6⟩, rfl⟩
        exact ⟨(cube_aut L F hα _).2 h3, α '' T, π i, (full_image L F hα _).2 h4, ⟨_, h5, h1 i⟩, ⟨w, h6, rfl⟩⟩
      · rintro ⟨h3, T, i, h4, h5, h6⟩
        obtain ⟨i, rfl⟩ := sj i
        have e := Set.image_preimage_eq T α.surjective
        have ew := α.apply_symm_apply w
        refine ⟨α.symm w, ⟨(cube_aut L F hα _).1 (by rwa [ew]), α ⁻¹' T, i, (full_image L F hα _).1 (by rwa [e]), ?_, ?_⟩, ew⟩
        · show α _ ∈ T; rwa [h1]
        · show α _ ∈ T; rwa [ew]
    have co : ⇑((L.act g)⁻¹ * α) = ⇑(L.act g)⁻¹ ∘ α := rfl
    rw [co, Set.image_comp, im]
    ext w
    constructor
    · rintro ⟨_, ⟨i, t, rfl⟩, rfl⟩; exact ⟨i, t, back _⟩
    · rintro ⟨i, t, rfl⟩; exact ⟨_, ⟨i, t, rfl⟩, back _⟩

end

example : type_of% @full_facets_and_cycles := @full_facets_and_cycles_short

end PL.N2.Ex.Large
