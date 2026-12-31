/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NamelessShapes.DimensionFour

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

After Theorem A: every non-empty finite graph, also with loops and multiple edges, is the shape space without names of a 4-polytope

=== HAND PROOF
Let `G` be a finite graph with the vertices `V`, the edges `E`, and the start `s e` and the end `t e` of each edge. The space `|G|` is the quotient of the disjoint union of the points of `V` and one interval `[0,1]` for each edge, in which `0` of the edge `e` is glued to `s e` and `1` is glued to `t e`.
Put two new vertices `(e,0)`, `(e,1)` on each edge `e`. Let `K` be the complex on `V ∪ E × {0,1}` whose members are the non-empty subsets of the sets `{v}`, `{s e, (e,0)}`, `{(e,0), (e,1)}`, `{(e,1), t e}`. Its members have at most two elements.
Map a vertex `v` to the point `v` of `|K|`, and the point `x` of the edge `e` to the point with the weights
`max(0, 1-3x)` at `s e`, `max(0, min(3x, 2-3x))` at `(e,0)`, `max(0, min(3x-1, 3-3x))` at `(e,1)`, `max(0, 3x-2)` at `t e`; if `s e = t e`, the first and the last weight are added. The sum of the weights is `1`. For `x ≤ 1/3` only the first two are not `0`, for `1/3 ≤ x ≤ 2/3` only the middle two, and for `x ≥ 2/3` only the last two. So the image is in `|K|`. The map is continuous, and it respects the gluing.
It is onto: a point of `|K|` with the support in `{s e, (e,0)}` and the weight `w` at `(e,0)` is the image of `x = w/3`; for `{(e,0), (e,1)}` and the weight `w` at `(e,1)` take `x = (1+w)/3`; for `{(e,1), t e}` and the weight `w` at `t e` take `x = (2+w)/3`.
It is one-to-one on `|G|`: each point of `|G|` is a vertex or an inner point of an edge. An inner point of the edge `e` has a weight that is not `0` at `(e,0)` or at `(e,1)`, and at no other new vertex; a vertex has none. So the image shows the edge. The two weights at `(e,0)` and `(e,1)` determine `x` in `(0,1)`: if the second is `0`, the first is `3x`; if the first is `0`, the second is `3-3x`; else the second is `3x-1`.
`|G|` is compact and `|K|` is a Hausdorff space, so the continuous bijection is a homeomorphism. If `V` is not empty, then `|K|` is not empty, and part (ii) of Theorem A for `K`, the empty subcomplex and `d = 4` gives the polytope.

=== FIDELITY
Printed (after Theorem A): "In particular every non-empty finite graph is, up to homeomorphism, the shape space without names of a 4-polytope."
Lean: `GraphSpace s t` is the space of the finite graph with the vertices `V`, the edges `E` and the end points `s`, `t : E → V`. No condition is put on `s` and `t`: loops (`s e = t e`), multiple edges and vertices without an edge are allowed, and the graph need not be connected. The direction of an edge is only a name for its two ends. "Non-empty": `V` is not empty.
`finite_graph_is_complex` : `GraphSpace s t` is homeomorphic to `|K|` for a finite complex `K` of dimension at most `1`. `finite_graph` : the printed sentence, for each such graph. The number `N` of vertices of the polytope is not in the printed sentence, so the theorem says more than the print.

Reader verdict (the Lean statements were read without the printed text, and then compared with it): `finite_graph` STRONGER: loops and multiple edges are allowed, and the polytope has more than `N` vertices for each `N`. `finite_graph_is_complex` STRONGER: it is for all finite multigraphs; it has no printed statement of its own.
-/

open Set Topology

namespace NamelessShapes.Remarks

open NamelessShapes.Challenge

section

variable {V E : Type}

/-- The disjoint union of the vertices of a graph and of one interval `[0,1]` for each edge. -/
abbrev GraphPieces (V E : Type) : Type := (Σ _ : V, Unit) ⊕ (Σ _ : E, unitInterval)

/-- The gluing: the point `0` of the edge `e` is the vertex `s e`, and the point `1` is the vertex `t e`. -/
inductive Glue (s t : E → V) : GraphPieces V E → GraphPieces V E → Prop
  | start (e : E) : Glue s t (.inr ⟨e, 0⟩) (.inl ⟨s e, ()⟩)
  | finish (e : E) : Glue s t (.inr ⟨e, 1⟩) (.inl ⟨t e, ()⟩)

/-- The space of the graph with the vertices `V`, the edges `E` and the end points `s e`, `t e` of the edge `e`, with the quotient topology. Loops and multiple edges are allowed. -/
def GraphSpace (s t : E → V) : Type := Quot (Glue s t)

instance (s t : E → V) : TopologicalSpace (GraphSpace s t) := inferInstanceAs (TopologicalSpace (Quot (Glue s t)))

/-- the weights of the point `x` of an edge at the start, at the two new vertices, and at the end -/
def wA (x : ℝ) : ℝ := max 0 (1 - 3 * x)
/-- the weight at the first new vertex -/
def wB (x : ℝ) : ℝ := max 0 (min (3 * x) (2 - 3 * x))
/-- the weight at the second new vertex -/
def wC (x : ℝ) : ℝ := max 0 (min (3 * x - 1) (3 - 3 * x))
/-- the weight at the end -/
def wD (x : ℝ) : ℝ := max 0 (3 * x - 2)

theorem weights_first {x : ℝ} (h0 : 0 ≤ x) (h : x ≤ 1 / 3) : wA x = 1 - 3 * x ∧ wB x = 3 * x ∧ wC x = 0 ∧ wD x = 0 := by
  refine ⟨max_eq_right (by linarith), ?_, max_eq_left ((min_le_left _ _).trans (by linarith)), max_eq_left (by linarith)⟩
  rw [wB, min_eq_left (by linarith), max_eq_right (by linarith)]

theorem weights_middle {x : ℝ} (h0 : 1 / 3 ≤ x) (h : x ≤ 2 / 3) : wA x = 0 ∧ wB x = 2 - 3 * x ∧ wC x = 3 * x - 1 ∧ wD x = 0 := by
  refine ⟨max_eq_left (by linarith), ?_, ?_, max_eq_left (by linarith)⟩
  · rw [wB, min_eq_right (by linarith), max_eq_right (by linarith)]
  · rw [wC, min_eq_left (by linarith), max_eq_right (by linarith)]

theorem weights_last {x : ℝ} (h0 : 2 / 3 ≤ x) (h : x ≤ 1) : wA x = 0 ∧ wB x = 0 ∧ wC x = 3 - 3 * x ∧ wD x = 3 * x - 2 := by
  refine ⟨max_eq_left (by linarith), max_eq_left ((min_le_right _ _).trans (by linarith)), ?_, max_eq_right (by linarith)⟩
  rw [wC, min_eq_right (by linarith), max_eq_right (by linarith)]

theorem weights_cases {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    (x ≤ 1 / 3 ∧ wA x = 1 - 3 * x ∧ wB x = 3 * x ∧ wC x = 0 ∧ wD x = 0) ∨ (1 / 3 ≤ x ∧ x ≤ 2 / 3 ∧ wA x = 0 ∧ wB x = 2 - 3 * x ∧ wC x = 3 * x - 1 ∧ wD x = 0) ∨
      (2 / 3 ≤ x ∧ wA x = 0 ∧ wB x = 0 ∧ wC x = 3 - 3 * x ∧ wD x = 3 * x - 2) := by
  rcases le_total x (1 / 3) with h | h
  · exact .inl ⟨h, weights_first h0 h⟩
  · rcases le_total x (2 / 3) with h' | h'
    · exact .inr (.inl ⟨h, h', weights_middle h h'⟩)
    · exact .inr (.inr ⟨h', weights_last h' h1⟩)

theorem weights_sum {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : wA x + wB x + wC x + wD x = 1 := by
  rcases weights_cases h0 h1 with ⟨_, a, b, c, d⟩ | ⟨_, _, a, b, c, d⟩ | ⟨_, a, b, c, d⟩ <;> rw [a, b, c, d] <;> ring

/-- the weights at the two new vertices determine an inner point of the edge -/
theorem weights_inj {x y : ℝ} (x0 : 0 < x) (x1 : x < 1) (y0 : 0 < y) (y1 : y < 1) (hB : wB x = wB y) (hC : wC x = wC y) : x = y := by
  rcases weights_cases x0.le x1.le with ⟨_, _, b, c, _⟩ | ⟨_, _, _, b, c, _⟩ | ⟨_, _, b, c, _⟩ <;>
    rcases weights_cases y0.le y1.le with ⟨_, _, b', c', _⟩ | ⟨_, _, _, b', c', _⟩ | ⟨_, _, b', c', _⟩ <;>
    rw [b, b'] at hB <;> rw [c, c'] at hC <;> linarith

/-- an inner point of the edge has a weight at a new vertex -/
theorem weights_inner {x : ℝ} (x0 : 0 < x) (x1 : x < 1) : wB x ≠ 0 ∨ wC x ≠ 0 := by
  by_contra h
  push Not at h
  rcases weights_cases x0.le x1.le with ⟨_, _, b, c, _⟩ | ⟨_, _, _, b, c, _⟩ | ⟨_, _, b, c, _⟩ <;> rw [b, c] at h <;> obtain ⟨h1, h2⟩ := h <;> linarith

variable [DecidableEq V] [DecidableEq E]

/-- the point of the subdivided edge `e` with the parameter `x` -/
def edgePoint (s t : E → V) (e : E) (x : ℝ) : V ⊕ E × Bool → ℝ :=
  Pi.single (.inl (s e)) (wA x) + Pi.single (.inr (e, false)) (wB x) + Pi.single (.inr (e, true)) (wC x) + Pi.single (.inl (t e)) (wD x)

theorem edgePoint_inl (s t : E → V) (e : E) (x : ℝ) (v : V) : edgePoint s t e x (.inl v) = (if v = s e then wA x else 0) + if v = t e then wD x else 0 := by
  simp [edgePoint, Pi.single_apply]

theorem edgePoint_false (s t : E → V) (e : E) (x : ℝ) (e' : E) : edgePoint s t e x (.inr (e', false)) = if e' = e then wB x else 0 := by
  simp [edgePoint, Pi.single_apply]

theorem edgePoint_true (s t : E → V) (e : E) (x : ℝ) (e' : E) : edgePoint s t e x (.inr (e', true)) = if e' = e then wC x else 0 := by
  simp [edgePoint, Pi.single_apply]

/-- the map of the pieces of the graph to the points of the subdivided graph -/
def piecePoint (s t : E → V) : GraphPieces V E → V ⊕ E × Bool → ℝ :=
  Sum.elim (fun v => Pi.single (.inl v.1) 1) fun p => edgePoint s t p.1 p.2

theorem edgePoint_zero (s t : E → V) (e : E) : edgePoint s t e 0 = Pi.single (.inl (s e)) 1 := by
  obtain ⟨a, b, c, d⟩ := weights_first (x := 0) le_rfl (by norm_num)
  rw [edgePoint, a, b, c, d]; simp

theorem edgePoint_one (s t : E → V) (e : E) : edgePoint s t e 1 = Pi.single (.inl (t e)) 1 := by
  obtain ⟨a, b, c, d⟩ := weights_last (x := 1) (by norm_num) le_rfl
  rw [edgePoint, a, b, c, d]; norm_num

/-- the complex of the subdivided graph: two new vertices on each edge -/
def graphComplex (s t : E → V) : Set (Finset (V ⊕ E × Bool)) :=
  {F | F.Nonempty ∧ ((∃ v, F ⊆ {.inl v}) ∨ ∃ e, F ⊆ {.inl (s e), .inr (e, false)} ∨ F ⊆ {.inr (e, false), .inr (e, true)} ∨ F ⊆ {.inr (e, true), .inl (t e)})}

theorem graphComplex_complex (s t : E → V) : IsComplex (graphComplex s t) := by
  rintro F ⟨n, h⟩
  refine ⟨n, fun F' i n' => ⟨n', ?_⟩⟩
  rcases h with ⟨v, h⟩ | ⟨e, h | h | h⟩
  · exact .inl ⟨v, i.trans h⟩
  · exact .inr ⟨e, .inl (i.trans h)⟩
  · exact .inr ⟨e, .inr (.inl (i.trans h))⟩
  · exact .inr ⟨e, .inr (.inr (i.trans h))⟩

theorem graphComplex_card (s t : E → V) : ∀ F ∈ graphComplex s t, F.card ≤ 1 + 1 := by
  rintro F ⟨-, ⟨v, h⟩ | ⟨e, h | h | h⟩⟩
  · exact (Finset.card_le_card h).trans (by simp)
  all_goals exact (Finset.card_le_card h).trans Finset.card_le_two

variable [Fintype V] [Fintype E]

/-- a point of the standard simplex is in `|K|` if its non-zero coordinates are in a set that has all its non-empty subsets in `K` -/
theorem mem_of_support {s t : E → V} {x : V ⊕ E × Bool → ℝ} (h0 : ∀ i, 0 ≤ x i) (h1 : ∑ i, x i = 1) {G : Finset (V ⊕ E × Bool)}
    (hG : ∀ F : Finset (V ⊕ E × Bool), F.Nonempty → F ⊆ G → F ∈ graphComplex s t) (h : ∀ i, x i ≠ 0 → i ∈ G) : x ∈ space (graphComplex s t) := by
  refine ⟨h0, h1, Finset.univ.filter fun i => x i ≠ 0, hG _ ?_ fun i hi => h i (Finset.mem_filter.1 hi).2, fun i => by simp⟩
  by_contra n
  rw [Finset.not_nonempty_iff_eq_empty] at n
  rw [Finset.sum_eq_zero fun i _ => by
    by_contra q; exact Finset.notMem_empty i (n ▸ Finset.mem_filter.2 ⟨Finset.mem_univ i, q⟩)] at h1
  exact zero_ne_one h1

theorem piecePoint_mem (s t : E → V) (p : GraphPieces V E) : piecePoint s t p ∈ space (graphComplex s t) := by
  rcases p with ⟨v, -⟩ | ⟨e, x, x0, x1⟩
  · refine mem_of_support (G := {.inl v}) (fun i => ?_) ?_ (fun F n i => ⟨n, .inl ⟨v, i⟩⟩) fun i hi => ?_
    · show 0 ≤ (Pi.single (.inl v) 1 : V ⊕ E × Bool → ℝ) i
      rw [Pi.single_apply]; split_ifs <;> norm_num
    · show ∑ i, (Pi.single (.inl v) 1 : V ⊕ E × Bool → ℝ) i = 1
      simp
    · rw [Finset.mem_singleton]
      by_contra q
      exact hi (Pi.single_eq_of_ne q _)
  · show edgePoint s t e x ∈ _
    have p0 : ∀ i, 0 ≤ edgePoint s t e x i := by
      have a : 0 ≤ wA x := le_max_left _ _
      have b : 0 ≤ wB x := le_max_left _ _
      have c : 0 ≤ wC x := le_max_left _ _
      have d : 0 ≤ wD x := le_max_left _ _
      rintro (v | ⟨e', _ | _⟩)
      · rw [edgePoint_inl]; split_ifs <;> linarith
      · rw [edgePoint_false]; split_ifs <;> linarith
      · rw [edgePoint_true]; split_ifs <;> linarith
    have p1 : ∑ i, edgePoint s t e x i = 1 := by
      rw [← weights_sum x0 x1]
      simp only [edgePoint, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ, ite_true]
    rcases weights_cases x0 x1 with ⟨_, _, _, c, d⟩ | ⟨_, _, a, _, _, d⟩ | ⟨_, a, b, _, _⟩
    · refine mem_of_support (G := {.inl (s e), .inr (e, false)}) p0 p1 (fun F n i => ⟨n, .inr ⟨e, .inl i⟩⟩) ?_
      rintro (v | ⟨e', _ | _⟩) h
      · rw [edgePoint_inl, d] at h; by_contra q; simp_all
      · rw [edgePoint_false] at h; by_contra q; simp_all
      · rw [edgePoint_true, c] at h; simp at h
    · refine mem_of_support (G := {.inr (e, false), .inr (e, true)}) p0 p1 (fun F n i => ⟨n, .inr ⟨e, .inr (.inl i)⟩⟩) ?_
      rintro (v | ⟨e', _ | _⟩) h
      · rw [edgePoint_inl, a, d] at h; simp at h
      · rw [edgePoint_false] at h; by_contra q; simp_all
      · rw [edgePoint_true] at h; by_contra q; simp_all
    · refine mem_of_support (G := {.inr (e, true), .inl (t e)}) p0 p1 (fun F n i => ⟨n, .inr ⟨e, .inr (.inr i)⟩⟩) ?_
      rintro (v | ⟨e', _ | _⟩) h
      · rw [edgePoint_inl, a] at h; by_contra q; simp_all
      · rw [edgePoint_false, b] at h; simp at h
      · rw [edgePoint_true] at h; by_contra q; simp_all

/-- a point of the simplex with its non-zero coordinates in `{a, b}`, `a ≠ b` -/
theorem pair_point {ι : Type} [Fintype ι] [DecidableEq ι] {x : ι → ℝ} {a b : ι} (n : a ≠ b) (h1 : ∑ i, x i = 1) (h : ∀ i, x i ≠ 0 → i ∈ ({a, b} : Finset ι)) :
    x a + x b = 1 ∧ x = Pi.single a (x a) + Pi.single b (x b) := by
  have z : ∀ i, i ≠ a → i ≠ b → x i = 0 := fun i p q => by
    by_contra r
    have := h i r
    rw [Finset.mem_insert, Finset.mem_singleton] at this
    exact this.elim p q
  constructor
  · rw [← h1, ← Finset.sum_pair n]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by by_contra r; exact hi (h i r)
  · funext i
    by_cases p : i = a
    · subst p; simp [Pi.single_eq_of_ne n]
    · by_cases q : i = b
      · subst q; simp [Pi.single_eq_of_ne n.symm]
      · simp [Pi.single_eq_of_ne p, Pi.single_eq_of_ne q, z i p q]

theorem piecePoint_onto (s t : E → V) {y : V ⊕ E × Bool → ℝ} (hy : y ∈ space (graphComplex s t)) : ∃ p, piecePoint s t p = y := by
  obtain ⟨h0, h1, F, ⟨-, hF⟩, hs⟩ := hy
  rcases hF with ⟨v, h⟩ | ⟨e, h | h | h⟩
  · refine ⟨.inl ⟨v, ()⟩, ?_⟩
    have z : ∀ i, i ≠ .inl v → y i = 0 := fun i p => by
      by_contra r; exact p (Finset.mem_singleton.1 (h ((hs i).2 r)))
    have o : y (.inl v) = 1 := by rw [← h1]; exact (Finset.sum_eq_single _ (fun i _ p => z i p) (by simp)).symm
    funext i
    show (Pi.single (.inl v) 1 : V ⊕ E × Bool → ℝ) i = y i
    by_cases p : i = .inl v
    · rw [p, o, Pi.single_eq_same]
    · rw [z i p, Pi.single_eq_of_ne p]
  · obtain ⟨o, q⟩ := pair_point (by simp) h1 fun i r => h ((hs i).2 r)
    have u := h0 (.inl (s e)); have w := h0 (.inr (e, false))
    refine ⟨.inr ⟨e, y (.inr (e, false)) / 3, by constructor <;> linarith⟩, ?_⟩
    show edgePoint s t e (y (.inr (e, false)) / 3) = y
    obtain ⟨a, b, c, d⟩ := weights_first (x := y (.inr (e, false)) / 3) (by linarith) (by linarith)
    rw [edgePoint, a, b, c, d, Pi.single_zero, Pi.single_zero, add_zero, add_zero]
    conv_rhs => rw [q]
    congr 2 <;> linarith
  · obtain ⟨o, q⟩ := pair_point (by simp) h1 fun i r => h ((hs i).2 r)
    have u := h0 (.inr (e, false)); have w := h0 (.inr (e, true))
    refine ⟨.inr ⟨e, (1 + y (.inr (e, true))) / 3, by constructor <;> linarith⟩, ?_⟩
    show edgePoint s t e ((1 + y (.inr (e, true))) / 3) = y
    obtain ⟨a, b, c, d⟩ := weights_middle (x := (1 + y (.inr (e, true))) / 3) (by linarith) (by linarith)
    rw [edgePoint, a, b, c, d, Pi.single_zero, Pi.single_zero, zero_add, add_zero]
    conv_rhs => rw [q]
    congr 2 <;> linarith
  · obtain ⟨o, q⟩ := pair_point (by simp) h1 fun i r => h ((hs i).2 r)
    have u := h0 (.inr (e, true)); have w := h0 (.inl (t e))
    refine ⟨.inr ⟨e, (2 + y (.inl (t e))) / 3, by constructor <;> linarith⟩, ?_⟩
    show edgePoint s t e ((2 + y (.inl (t e))) / 3) = y
    obtain ⟨a, b, c, d⟩ := weights_last (x := (2 + y (.inl (t e))) / 3) (by linarith) (by linarith)
    rw [edgePoint, a, b, c, d, Pi.single_zero, Pi.single_zero, zero_add, zero_add]
    conv_rhs => rw [q]
    congr 2 <;> linarith

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
/-- each point of the graph is a vertex or an inner point of an edge -/
theorem graph_cases (s t : E → V) (q : GraphSpace s t) :
    (∃ v, q = Quot.mk _ (.inl ⟨v, ()⟩)) ∨ ∃ (e : E) (x : unitInterval), 0 < (x : ℝ) ∧ (x : ℝ) < 1 ∧ q = Quot.mk _ (.inr ⟨e, x⟩) := by
  obtain ⟨p, rfl⟩ := Quot.exists_rep q
  rcases p with ⟨v, -⟩ | ⟨e, x⟩
  · exact .inl ⟨v, rfl⟩
  · by_cases h0 : x = 0
    · subst h0; exact .inl ⟨s e, Quot.sound (.start e)⟩
    · by_cases h1 : x = 1
      · subst h1; exact .inl ⟨t e, Quot.sound (.finish e)⟩
      · exact .inr ⟨e, x, unitInterval.pos_iff_ne_zero.2 h0, unitInterval.lt_one_iff_ne_one.2 h1, rfl⟩

/-- the map of the space of the graph to `|K|` -/
def graphMap (s t : E → V) : GraphSpace s t → space (graphComplex s t) :=
  Quot.lift (fun p => ⟨piecePoint s t p, piecePoint_mem s t p⟩) fun p q h => Subtype.ext (by
    cases h with
    | start e => exact edgePoint_zero s t e
    | finish e => exact edgePoint_one s t e)

theorem continuous_graphMap (s t : E → V) : Continuous (graphMap s t) := by
  refine continuous_quot_lift _ (Continuous.subtype_mk ?_ _)
  have c : Continuous wA ∧ Continuous wB ∧ Continuous wC ∧ Continuous wD := by
    unfold wA wB wC wD
    refine ⟨?_, ?_, ?_, ?_⟩ <;> fun_prop
  obtain ⟨a, b, c, d⟩ := c
  refine continuous_sum_dom.2 ⟨continuous_sigma fun v => continuous_of_discreteTopology, continuous_sigma fun e => ?_⟩
  refine continuous_pi fun i => ?_
  show Continuous fun x : unitInterval => edgePoint s t e x i
  rcases i with v | ⟨e', _ | _⟩
  · simp only [edgePoint_inl]; split_ifs <;> fun_prop
  · simp only [edgePoint_false]; split_ifs <;> fun_prop
  · simp only [edgePoint_true]; split_ifs <;> fun_prop

theorem graphMap_injective (s t : E → V) : Function.Injective (graphMap s t) := by
  have ve : ∀ (v : V) (e : E) (x : unitInterval), 0 < (x : ℝ) → (x : ℝ) < 1 → (Pi.single (.inl v) 1 : V ⊕ E × Bool → ℝ) ≠ edgePoint s t e x := by
    intro v e x x0 x1 h
    have b := congrFun h (.inr (e, false)); have c := congrFun h (.inr (e, true))
    rw [edgePoint_false, Pi.single_eq_of_ne (by simp), ite_eq_left rfl] at b
    rw [edgePoint_true, Pi.single_eq_of_ne (by simp), ite_eq_left rfl] at c
    exact (weights_inner x0 x1).elim (fun n => n b.symm) fun n => n c.symm
  intro q q' h
  have h' : (graphMap s t q : V ⊕ E × Bool → ℝ) = graphMap s t q' := congrArg Subtype.val h
  rcases graph_cases s t q with ⟨v, rfl⟩ | ⟨e, x, x0, x1, rfl⟩ <;> rcases graph_cases s t q' with ⟨v', rfl⟩ | ⟨e', x', x0', x1', rfl⟩
  · have k : (Pi.single (.inl v) 1 : V ⊕ E × Bool → ℝ) = Pi.single (.inl v') 1 := h'
    have k' := congrFun k (.inl v)
    rw [Pi.single_eq_same, Pi.single_apply] at k'
    have : v = v' := by by_contra n; simp [n] at k'
    rw [this]
  · exact absurd h' (ve v e' x' x0' x1')
  · exact absurd h'.symm (ve v' e x x0 x1)
  · have k : edgePoint s t e x = edgePoint s t e' x' := h'
    have b := congrFun k (.inr (e, false)); have c := congrFun k (.inr (e, true))
    rw [edgePoint_false, edgePoint_false, ite_eq_left rfl] at b
    rw [edgePoint_true, edgePoint_true, ite_eq_left rfl] at c
    have ee : e = e' := by
      by_contra n
      rw [ite_eq_right n] at b c
      exact (weights_inner x0 x1).elim (fun n => n b) fun n => n c
    subst ee
    rw [ite_eq_left rfl] at b c
    rw [Subtype.ext (weights_inj x0 x1 x0' x1' b c)]

theorem graphMap_surjective (s t : E → V) : Function.Surjective (graphMap s t) := fun y => by
  obtain ⟨p, hp⟩ := piecePoint_onto s t y.2
  exact ⟨Quot.mk _ p, Subtype.ext hp⟩

instance (s t : E → V) : CompactSpace (GraphSpace s t) := inferInstanceAs (CompactSpace (Quot (Glue s t)))

/-- the space of the graph is homeomorphic to `|K|` for the subdivided graph `K` -/
noncomputable def graphHomeo (s t : E → V) : GraphSpace s t ≃ₜ space (graphComplex s t) :=
  (continuous_graphMap s t).homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ ⟨graphMap_injective s t, graphMap_surjective s t⟩)

end

/-- A finite graph, with loops and multiple edges allowed, is homeomorphic to `|K|` for a finite complex `K` of dimension at most `1`. -/
theorem finite_graph_is_complex {V E : Type} [Fintype V] [Fintype E] (s t : E → V) :
    ∃ (ι : Type) (_ : Fintype ι) (K : Set (Finset ι)), IsComplex K ∧ (∀ F ∈ K, F.card ≤ 1 + 1) ∧ Nonempty (GraphSpace s t ≃ₜ space K) := by
  classical
  exact ⟨V ⊕ E × Bool, inferInstance, graphComplex s t, graphComplex_complex s t, graphComplex_card s t, ⟨graphHomeo s t⟩⟩

/-- **After Theorem A.** Every non-empty finite graph, with loops and multiple edges allowed, is homeomorphic to the shape space without names of a `4`-polytope with more than `N` vertices, for each `N`. -/
theorem finite_graph {V E : Type} [Fintype V] [Fintype E] [Nonempty V] (s t : E → V) (N : ℕ) :
    ∃ (V' : Type) (_ : Fintype V') (v : V' → Fin 4 → ℝ), N < Fintype.card V' ∧ IsPolytope v ∧ Nonempty (ShapeSpace₀ v ≃ₜ GraphSpace s t) := by
  obtain ⟨ι, _, K, hK, h1, ⟨H⟩⟩ := finite_graph_is_complex s t
  have e : space (∅ : Set (Finset ι)) = ∅ := Set.eq_empty_of_forall_notMem fun x hx => by
    obtain ⟨-, -, F, hF, -⟩ := hx; exact hF
  have ne : space K ≠ space (∅ : Set (Finset ι)) := fun h => by
    have k : (H (Quot.mk _ (.inl ⟨Classical.arbitrary V, ()⟩)) : ι → ℝ) ∈ space (∅ : Set (Finset ι)) := h ▸ (H _).2
    rw [e] at k; exact k
  obtain ⟨V', fV, v, a, b, ⟨T⟩⟩ := dimension_four_complex K ∅ hK (fun F hF => absurd hF (Set.notMem_empty F)) (Set.empty_subset _) ne (fun F hF => (h1 F hF).trans (by omega)) N
  exact ⟨V', fV, v, a, b, ⟨(T.trans (Homeomorph.setCongr (by rw [e, Set.sdiff_empty]))).trans H.symm⟩⟩

end NamelessShapes.Remarks
