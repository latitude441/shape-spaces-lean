/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.NamelessSpaces.StepExact

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # Nameless spaces: five steps

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PL.N2.Ex

open PU6 (IsPolytope IsFace IsCombIso)

open PT4Fin (IsFacet)

open scoped Classical

variable {r : ℕ} {G W : Type} [Group G]

/-- THE POLYTOPE `P` with its `|G|` large hosts `g`, `g ∈ G` (the host at `g v₀`), `d = r + 4`: the vertex `u` of the host `g` has the name `lg (g, u)`, `act` is the map `s` of the paper, and
(eq:own): each facet of `P` that contains a side or a cube form of a large host is a facet `q_k = 0` of this host, that is the facet of a vertex `q` of `Q`; the facet of a vertex `q` of `Q` at which a side or a cube form is 0 is a facet of `P`;
the number of the other facets of `P` is bounded by `b` -/
structure Large (H : Host r) (G W : Type) [Group G] (P : W → Fin (r + 4) → ℝ) (b : ℕ) where
  poly : IsPolytope P
  lg : G × H.U → W
  inj : Function.Injective lg
  act : G →* Equiv.Perm W
  act_lg : ∀ g h u, act g (lg (h, u)) = lg (g * h, u)
  act_aut : ∀ g, IsCombIso P P (act g)
  own : ∀ F, IsFacet P F → ∀ g u, H.sideU u ∨ H.cubeU u → lg (g, u) ∈ F → ∃ q ∈ H.Ex, F = (fun u => lg (g, u)) '' H.zer q
  isf : ∀ g, ∀ q ∈ H.Ex, (∃ u, (H.sideU u ∨ H.cubeU u) ∧ H.fn u q = 0) → IsFacet P ((fun u => lg (g, u)) '' H.zer q)
  oth : {F | IsFacet P F ∧ ¬ ∃ g, ∃ q ∈ H.Ex, F = (fun u => lg (g, u)) '' H.zer q}.ncard ≤ b

variable {H : Host r} {P : W → Fin (r + 4) → ℝ} {b : ℕ}

namespace Large

variable (L : Large H G W P b)

/-- the facet of the host `g` at the vertex `q` of `Q` -/
def Fq (g : G) (q : Pt r) : Set W := (fun u => L.lg (g, u)) '' H.zer q

/-- the sides and the cube forms of all large hosts -/
def Side (w : W) : Prop := ∃ g u, H.sideU u ∧ w = L.lg (g, u)

def Cube (w : W) : Prop := ∃ g u, H.cubeU u ∧ w = L.lg (g, u)

variable {L}

theorem mem_Fq {g g' : G} {u : H.U} {q : Pt r} : L.lg (g, u) ∈ L.Fq g' q ↔ g = g' ∧ H.fn u q = 0 := by
  constructor
  · rintro ⟨u', h1, h2⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ L.inj h2
    exact ⟨rfl, h1⟩
  · rintro ⟨rfl, h⟩; exact ⟨u, h, rfl⟩

theorem fac_pt (g : G) {x z J} (h : H.valid x z J) : IsFacet P (L.Fq g (H.pt x z J)) :=
  L.isf g _ (Host.pt_ex h) ⟨.a x, Or.inl trivial, Host.a_pt.2 (Or.inl rfl)⟩

theorem Fq_inj {g g' : G} {x x' z z' J J'} (h : L.Fq g (H.pt x z J) = L.Fq g' (H.pt x' z' J')) : g = g' ∧ x = x' ∧ z = z' ∧ J = J' := by
  have h1 : L.lg (g, .a x) ∈ L.Fq g' (H.pt x' z' J') := h ▸ mem_Fq.2 ⟨rfl, Host.a_pt.2 (Or.inl rfl)⟩
  obtain rfl := (mem_Fq.1 h1).1
  refine ⟨rfl, Host.zer_inj (Set.ext fun u => ?_)⟩
  have := congrArg (fun F => L.lg (g, u) ∈ F) h
  simp only [mem_Fq, true_and, eq_iff_iff] at this
  exact this

/-- the number of the facets that contain a vertex -/
noncomputable def cnt (P : W → Fin (r + 4) → ℝ) (w : W) : ℕ := {F | IsFacet P F ∧ w ∈ F}.ncard

/-! ### Automorphisms and facets -/
omit [Group G] in
theorem facet_im {α : Equiv.Perm W} (hα : IsCombIso P P α) {F : Set W} (h : IsFacet P F) : IsFacet P (α '' F) := by
  refine ⟨(hα F).1 h.1, fun q => h.2.1 ?_, fun Z hZ sZ => ?_⟩
  · rw [Set.eq_univ_iff_forall] at q ⊢
    intro w; obtain ⟨v, hv, e⟩ := q (α w); rwa [← α.injective e]
  · have e : Z = α '' (α ⁻¹' Z) := (Set.image_preimage_eq Z α.surjective).symm
    rw [e] at hZ ⊢
    rcases h.2.2 (α ⁻¹' Z) ((hα _).2 hZ) (fun w hw => sZ ⟨w, hw, rfl⟩) with q | q
    · exact Or.inl (by rw [q])
    · exact Or.inr (by rw [q, Set.image_univ, α.surjective.range_eq])

omit [Group G] in
theorem comb_symm' {α : Equiv.Perm W} (hα : IsCombIso P P α) : IsCombIso P P α.symm := PT4.G.comb_symm hα

omit [Group G] in
theorem facet_iff {α : Equiv.Perm W} (hα : IsCombIso P P α) {F : Set W} : IsFacet P (α '' F) ↔ IsFacet P F :=
  ⟨fun h => by have := facet_im (comb_symm' hα) h; rwa [Equiv.symm_image_image] at this, facet_im hα⟩

omit [Group G] in
theorem cnt_aut {α : Equiv.Perm W} (hα : IsCombIso P P α) (w : W) : cnt P (α w) = cnt P w := by
  unfold cnt
  rw [← Set.ncard_image_of_injective {F | IsFacet P F ∧ w ∈ F} (Set.image_injective.2 α.injective)]
  congr 1
  ext F
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨α ⁻¹' F, ⟨(facet_iff hα).1 ?_, h2⟩, Set.image_preimage_eq F α.surjective⟩
    rwa [Set.image_preimage_eq F α.surjective]
  · rintro ⟨F, ⟨h1, h2⟩, rfl⟩; exact ⟨facet_im hα h1, w, h2, rfl⟩

section

variable [Finite W] (F : H.Facts b) (L)

include F

omit [Finite W] in
theorem big1 : 256 * 2 ^ r * (b + 1) ≤ H.N := by have := F.big; rw [pow_add] at this; linarith

/-- a side of `A` lies on at least `N/4 - b` facets -/
theorem low_a (g : G) (i : Fin H.nA) : H.N ≤ 4 * (cnt P (L.lg (g, .a i)) + b) := by
  refine (F.col i).trans (Nat.mul_le_mul_left 4 (Nat.add_le_add_right ?_ b))
  refine Host.le_ncard _ _ (fun z => L.Fq g (H.pt i z ∅)) (fun z hz => ?_) fun z _ z' _ h => (Fq_inj h).2.2.1
  exact ⟨fac_pt g ((Finset.mem_filter.1 hz).2 _), mem_Fq.2 ⟨rfl, Host.a_pt.2 (Or.inl rfl)⟩⟩

theorem low_b (g : G) (i : Fin H.nB) : H.N ≤ 4 * (cnt P (L.lg (g, .b i)) + b) := by
  refine (F.row i).trans (Nat.mul_le_mul_left 4 (Nat.add_le_add_right ?_ b))
  refine Host.le_ncard _ _ (fun x => L.Fq g (H.pt x i ∅)) (fun z hz => ?_) fun z _ z' _ h => (Fq_inj h).2.1
  exact ⟨fac_pt g ((Finset.mem_filter.1 hz).2 _), mem_Fq.2 ⟨rfl, Host.b_pt.2 (Or.inl rfl)⟩⟩

theorem low_c (g : G) (i : Fin r) (t : Bool) : H.nB * H.N ≤ 4 * (cnt P (L.lg (g, .c i t)) + H.nB * b) := by
  obtain ⟨J, hJ⟩ : ∃ J : Finset (Fin r), ∀ x z, (.c i t : H.U) ∈ H.zer (H.pt x z J) := by
    cases t
    · exact ⟨Finset.univ, fun x z => Host.cf_pt.2 (Finset.mem_univ i)⟩
    · exact ⟨∅, fun x z => Host.ct_pt.2 (Finset.notMem_empty i)⟩
  have h1 : (Finset.univ.sigma fun z : Fin H.nB => Finset.univ.filter fun x => ∀ J, H.valid x z J).card ≤ cnt P (L.lg (g, .c i t)) := by
    refine Host.le_ncard _ _ (fun p => L.Fq g (H.pt p.2 p.1 J)) (fun p hp => ?_) fun p _ p' _ h => ?_
    · exact ⟨fac_pt g ((Finset.mem_filter.1 (Finset.mem_sigma.1 hp).2).2 _), mem_Fq.2 ⟨rfl, hJ _ _⟩⟩
    · obtain ⟨-, h1, h2, -⟩ := Fq_inj h
      rcases p with ⟨p1, p2⟩; rcases p' with ⟨q1, q2⟩
      dsimp only at h1 h2; subst h1; subst h2; rfl
  rw [Finset.card_sigma] at h1
  have h2 : ∑ _z : Fin H.nB, H.N ≤ ∑ z : Fin H.nB, 4 * ((Finset.univ.filter fun x => ∀ J, H.valid x z J).card + b) := Finset.sum_le_sum fun z _ => F.row z
  rw [Finset.sum_const, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, smul_eq_mul] at h2
  omega

theorem up_side (g : G) (u : H.U) (hu : H.sideU u) : cnt P (L.lg (g, u)) ≤ b + 2 ^ r * (5 * H.nA) := by
  have sub : ∀ T : Set (Pt r), T = {q | q ∈ H.Ex ∧ H.fn u q = 0} → {F | IsFacet P F ∧ L.lg (g, u) ∈ F} ⊆ (fun q => L.Fq g q) '' T := by
    rintro _ rfl F ⟨h1, h2⟩
    obtain ⟨q, hq, rfl⟩ := L.own F h1 g u (Or.inl hu) h2
    exact ⟨q, ⟨hq, (mem_Fq.1 h2).2⟩, rfl⟩
  rcases u with i | j | ⟨i, t⟩ | k | k
  · obtain ⟨f1, f2⟩ := Host.side_a F i
    refine (Set.ncard_le_ncard (sub _ rfl) (Set.toFinite _)).trans ((Set.ncard_image_le f1).trans (f2.trans ?_))
    have : 2 ^ r * (5 * H.nB) ≤ 2 ^ r * (5 * H.nA) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by show H.N + 101 ≤ H.N + 101 + H.f; omega))
    omega
  · obtain ⟨f1, f2⟩ := Host.side_b F j
    exact (Set.ncard_le_ncard (sub _ rfl) (Set.toFinite _)).trans ((Set.ncard_image_le f1).trans f2)
  all_goals exact absurd hu id

/-- all other vertices lie on at most `2b` facets -/
theorem up_other (w : W) (h1 : ¬ L.Side w) (h2 : ¬ L.Cube w) : cnt P w ≤ 2 * b := by
  haveI : Finite H.U := Finite.of_injective (fun u => L.lg (1, u)) fun u u' h => (Prod.mk.injEq _ _ _ _ ▸ L.inj h).2
  have split : ∀ T : Set (Set W), T.ncard ≤ b → {F | IsFacet P F ∧ w ∈ F} ⊆ {F | IsFacet P F ∧ ¬ ∃ g, ∃ q ∈ H.Ex, F = L.Fq g q} ∪ T → cnt P w ≤ 2 * b := fun T hT hs => by
    have := (Set.ncard_le_ncard hs (Set.toFinite _)).trans (Set.ncard_union_le _ _)
    have o : {F | IsFacet P F ∧ ¬ ∃ g, ∃ q ∈ H.Ex, F = L.Fq g q}.ncard ≤ b := L.oth
    unfold cnt; omega
  by_cases hw : ∃ g u, w = L.lg (g, u)
  · obtain ⟨g, u, rfl⟩ := hw
    have cap : ∀ T : Set (Set H.U), T.ncard ≤ b → (∀ q ∈ H.Ex, H.fn u q = 0 → H.zer q ∈ T) → cnt P (L.lg (g, u)) ≤ 2 * b := fun T hT hs => by
      refine split ((fun F => (fun u => L.lg (g, u)) '' F) '' T) ((Set.ncard_image_le (Set.toFinite _)).trans hT) fun F hF => ?_
      by_cases q : ∃ g, ∃ q ∈ H.Ex, F = L.Fq g q
      · right
        obtain ⟨g', q, hq, rfl⟩ := q
        obtain ⟨rfl, hz⟩ := mem_Fq.1 hF.2
        exact ⟨_, hs q hq hz, rfl⟩
      · exact Or.inl ⟨hF.1, q⟩
    rcases u with i | j | ⟨i, t⟩ | k | k
    · exact absurd ⟨g, .a i, trivial, rfl⟩ h1
    · exact absurd ⟨g, .b j, trivial, rfl⟩ h1
    · exact absurd ⟨g, .c i t, trivial, rfl⟩ h2
    · exact cap _ (F.d1 k) fun q hq hz => ⟨q, hq, rfl, hz⟩
    · refine cap (H.zer '' {q | q ∈ H.Ex ∧ ∃ k, H.capu k q = 0}) ((Set.ncard_image_le F.d2.1).trans F.d2.2) fun q hq hz => ⟨q, ⟨hq, k, hz⟩, rfl⟩
  · refine split ∅ (by simp) fun F hF => Or.inl ⟨hF.1, ?_⟩
    rintro ⟨g, q, -, rfl⟩
    obtain ⟨u, -, e⟩ := hF.2
    exact hw ⟨g, u, e.symm⟩

theorem cube_iff (w : W) : L.Cube w ↔ H.nB * H.N ≤ 4 * (cnt P w + H.nB * b) := by
  have B1 := big1 F
  have B2 := F.fb
  have p : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  set c := 2 ^ r with hc
  have e1 : H.nA = H.N + 101 + H.f := rfl
  have e2 : H.nB = H.N + 101 := rfl
  constructor
  · rintro ⟨g, u, hu, rfl⟩
    rcases u with i | j | ⟨i, t⟩ | k | k
    all_goals first | exact absurd hu id | exact low_c L F g i t
  · intro h
    by_contra q
    have up : cnt P w ≤ 2 * b + c * (10 * H.N) := by
      by_cases s : L.Side w
      · obtain ⟨g, u, hu, rfl⟩ := s
        refine (up_side L F g u hu).trans ?_
        have : 5 * H.nA ≤ 10 * H.N := by nlinarith
        nlinarith [Nat.mul_le_mul_left c this]
      · exact (up_other L F w s q).trans (Nat.le_add_right _ _)
    rw [e2] at h
    zify at *
    have : (0:ℤ) ≤ b := by positivity
    nlinarith [mul_nonneg (sub_nonneg.2 B1) (by positivity : (0:ℤ) ≤ (H.N:ℤ)), mul_nonneg this (by positivity : (0:ℤ) ≤ (H.N:ℤ)), mul_nonneg (sub_nonneg.2 p) this, mul_nonneg (mul_nonneg (sub_nonneg.2 p) this) (by positivity : (0:ℤ) ≤ (H.N:ℤ)), mul_nonneg (sub_nonneg.2 p) (by positivity : (0:ℤ) ≤ (H.N:ℤ))]

theorem side_iff (w : W) : L.Side w ↔ ¬ L.Cube w ∧ H.N ≤ 4 * (cnt P w + b) := by
  have B1 := big1 F
  have p : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  constructor
  · rintro ⟨g, u, hu, rfl⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨g', u', hu', e⟩
      obtain ⟨-, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ L.inj e
      rcases u with i | j | ⟨i, t⟩ | k | k
      all_goals first | exact absurd hu id | exact absurd hu' id
    · rcases u with i | j | ⟨i, t⟩ | k | k
      · exact low_a L F g i
      · exact low_b L F g j
      all_goals exact absurd hu id
  · rintro ⟨h1, h2⟩
    by_contra q
    have := up_other L F w q h1
    nlinarith

theorem cube_aut {α : Equiv.Perm W} (hα : IsCombIso P P α) (w : W) : L.Cube (α w) ↔ L.Cube w := by rw [cube_iff L F, cube_iff L F, cnt_aut hα]

theorem side_aut {α : Equiv.Perm W} (hα : IsCombIso P P α) (w : W) : L.Side (α w) ↔ L.Side w := by rw [side_iff L F, side_iff L F, cnt_aut hα, cube_aut L F hα]

/-- SOURCE: "α maps the set of all cube forms to itself and the set of all sides to itself."
HAND PROOF. An automorphism keeps the number of the facets that contain a vertex. A cube form is 0 at the pairs (cell, level) for a suitable level; by (b) there are at least `n_B(N/4 - b)` cells that are valid at all levels. A side of `A` lies on at least `N/4 - b` facets, those of the cells of one column. on a side there are `2n_B` cells and `3n_B` edges with at most one more vertex each. So a side lies on at most `b + 2^r·5n_A` facets. Each other vertex lies on at most `2b` facets: `b` for the facets that belong to no large host and `b` for a cap. For large `N` the three ranges are disjoint.
FIDELITY. `α '' M = M` for the two sets. The setup is in two structures. `Host r` with `Host.Facts` is a large host: `N = N_* = N₁ = M₁`; the columns are the integers `0..N+100` and `f ≥ 1` non-integers less than `N - 5` in their order, the rows `0..N+100`; `A`, `B` are the polygons with the vertices `(x, x²)`, `(z, z²)`; the vertices of the host are the sides, the cube forms and the caps, as functions on `ℝ² × ℝ² × ℝ^r`;
`Q` is defined by them, its vertices are its extreme points, and `zer q` is the facet of `q`. `Facts` holds, with one bound `b` for all bounded numbers, the parts (b)-(f) of Lemma `lem:facts` (part (a) is in the lists of columns and rows; from (e) only the second sentence is used) and from its proof the sentence that a vertex of `{caps ≥ 0}` is a cell or a point inside an edge of `A × B` ([MF, Step A.e]).
"For large `N_*`" is `2^(r+8)(b+1) ≤ N`. `Large` is the polytope `P`, `d = r + 4`, with the `|G|` large hosts, the action of `G` on them, (eq:own), and the bound `b` for the number of the other facets. These data are hypotheses, as in the text before the steps; this theorem does not prove Lemma `lem:facts` or the construction. `G` need not be finite in the statement. -/
theorem three_kinds {α : Equiv.Perm W} (hα : IsCombIso P P α) : α '' {w | L.Cube w} = {w | L.Cube w} ∧ α '' {w | L.Side w} = {w | L.Side w} := by
  have c := cube_aut L F hα
  have s := side_aut L F hα
  constructor
  · ext w; constructor
    · rintro ⟨v, hv, rfl⟩; exact (c v).2 hv
    · intro h; exact ⟨α.symm w, (c _).1 (by rw [α.apply_symm_apply]; exact h), α.apply_symm_apply w⟩
  · ext w; constructor
    · rintro ⟨v, hv, rfl⟩; exact (s v).2 hv
    · intro h; exact ⟨α.symm w, (s _).1 (by rw [α.apply_symm_apply]; exact h), α.apply_symm_apply w⟩

end

/-! ### Step `st:cycles` -/
/-- a full facet: it contains at least four sides and at least `r` cube forms -/
def Full (L : Large H G W P b) (F : Set W) : Prop := IsFacet P F ∧ 4 ≤ {w | w ∈ F ∧ L.Side w}.ncard ∧ r ≤ {w | w ∈ F ∧ L.Cube w}.ncard

theorem poly_count {n : ℕ} [NeZero n] {x : Fin n → ℝ} (hx : StrictMono x) (hn : 3 ≤ n) {p : ℝ × ℝ} (hp : p ∈ Pg x) :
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

theorem pred_ne {n : ℕ} [NeZero n] (hn : 3 ≤ n) (x : Fin n) : x ≠ x - 1 := fun q =>
  one_ne hn (by have : x - x + 1 = x - 1 - x + 1 := congrArg (fun u => u - x + 1) q; rw [sub_self, zero_add] at this; rw [this]; abel)

theorem pair_full [Finite W] (g : G) {x z J} (h : H.valid x z J) : L.Full (L.Fq g (H.pt x z J)) := by
  refine ⟨fac_pt g h, ?_, ?_⟩
  · have k1 := pred_ne Host.hA x
    have k2 := pred_ne Host.hB z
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

/-- the full facets are the facets of the valid pairs (cell, level) -/
theorem full_iff [Finite W] (F : Set W) : L.Full F ↔ ∃ g x z J, H.valid x z J ∧ F = L.Fq g (H.pt x z J) := by
  constructor
  swap
  · rintro ⟨g, x, z, J, h, rfl⟩; exact pair_full g h
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨w, hw, g, u, hu, rfl⟩ : ({w | w ∈ F ∧ L.Side w}).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨q, hq, e0⟩ := L.own F h1 g u (Or.inl hu) hw
    obtain rfl : F = L.Fq g q := e0
    have qQ := (mem_extremePoints_iff_left.1 hq).1
    have c1 := poly_count H.mono Host.hA (p := q.1.1) fun i => qQ (.a i)
    have c2 := poly_count Host.zs_mono Host.hB (p := q.1.2) fun i => qQ (.b i)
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

/-- the number of the common full facets of two vertices -/
noncomputable def share (L : Large H G W P b) (w w' : W) : ℕ := {F | L.Full F ∧ w ∈ F ∧ w' ∈ F}.ncard

/-- an induction along a cycle -/
theorem fin_ind {n : ℕ} [NeZero n] (hn : 3 ≤ n) {p : Fin n → Prop} (h0 : p 0) (hs : ∀ i, p i → p (i + 1)) : ∀ i, p i := by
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
theorem rot {n : ℕ} [NeZero n] (hn : 3 ≤ n) {π : Fin n → Fin n} (inj : Function.Injective π) (h : ∀ i, π (i + 1) = π i + 1 ∨ π (i + 1) = π i - 1) :
    ∃ c, (∀ i, π i = c + i) ∨ ∀ i, π i = c - i := by
  have no : ∀ i, π (i + 1 + 1) ≠ π i := fun i q => two_ne hn (by have := inj q; rw [add_assoc] at this; simpa using this)
  refine ⟨π 0, ?_⟩
  rcases h 0 with q | q
  · left
    have st : ∀ i, π (i + 1) = π i + 1 := fin_ind hn q fun i hi => by
      rcases h (i + 1) with r | r
      · exact r
      · exact absurd (by rw [r, hi, add_sub_cancel_right]) (no i)
    exact fin_ind hn (by rw [add_zero]) fun i hi => by rw [st, hi, add_assoc]
  · right
    have st : ∀ i, π (i + 1) = π i - 1 := fin_ind hn q fun i hi => by
      rcases h (i + 1) with r | r
      · exact absurd (by rw [r, hi, sub_add_cancel]) (no i)
      · exact r
    exact fin_ind hn (by rw [sub_zero]) fun i hi => by rw [st, hi]; abel

section

variable [Finite W] (F : H.Facts b) (L)

include F

theorem full_aut {α : Equiv.Perm W} (hα : IsCombIso P P α) (T : Set W) : L.Full (α '' T) ↔ L.Full T := by
  have e : ∀ p : W → Prop, (∀ w, p (α w) ↔ p w) → {w | w ∈ α '' T ∧ p w}.ncard = {w | w ∈ T ∧ p w}.ncard := fun p hp => by
    rw [← Set.ncard_image_of_injective {w | w ∈ T ∧ p w} α.injective]
    congr 1; ext w; constructor
    · rintro ⟨⟨v, hv, rfl⟩, h⟩; exact ⟨v, ⟨hv, (hp v).1 h⟩, rfl⟩
    · rintro ⟨v, ⟨hv, h⟩, rfl⟩; exact ⟨⟨v, hv, rfl⟩, (hp v).2 h⟩
  unfold Full
  rw [facet_iff hα, e _ (side_aut L F hα), e _ (cube_aut L F hα)]

theorem share_aut {α : Equiv.Perm W} (hα : IsCombIso P P α) (w w' : W) : L.share (α w) (α w') = L.share w w' := by
  unfold share
  rw [← Set.ncard_image_of_injective {F | L.Full F ∧ w ∈ F ∧ w' ∈ F} (Set.image_injective.2 α.injective)]
  congr 1
  ext T
  constructor
  · rintro ⟨h1, h2, h3⟩
    have e := Set.image_preimage_eq T α.surjective
    exact ⟨α ⁻¹' T, ⟨(full_aut L F hα _).1 (by rwa [e]), h2, h3⟩, e⟩
  · rintro ⟨T, ⟨h1, h2, h3⟩, rfl⟩; exact ⟨(full_aut L F hα _).2 h1, ⟨w, h2, rfl⟩, ⟨w', h3, rfl⟩⟩

omit [Finite W] in
theorem big2 {c : ℕ} (h : H.N ≤ 4 * (c + b)) : 2 ^ (r + 2) < c := by
  have B1 := big1 F
  have p : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  rw [pow_add]
  nlinarith

/-- two consecutive sides have many common full facets -/
theorem next_a (g : G) (i : Fin H.nA) : 2 ^ (r + 2) < L.share (L.lg (g, .a i)) (L.lg (g, .a (i + 1))) := by
  refine big2 F ((F.col (i + 1)).trans (Nat.mul_le_mul_left 4 (Nat.add_le_add_right ?_ b)))
  refine Host.le_ncard _ _ (fun z => L.Fq g (H.pt (i + 1) z ∅)) (fun z hz => ?_) fun z _ z' _ h => (Fq_inj h).2.2.1
  exact ⟨pair_full g ((Finset.mem_filter.1 hz).2 _), mem_Fq.2 ⟨rfl, Host.a_pt.2 (Or.inr rfl)⟩, mem_Fq.2 ⟨rfl, Host.a_pt.2 (Or.inl rfl)⟩⟩

theorem next_b (g : G) (i : Fin H.nB) : 2 ^ (r + 2) < L.share (L.lg (g, .b i)) (L.lg (g, .b (i + 1))) := by
  refine big2 F ((F.row (i + 1)).trans (Nat.mul_le_mul_left 4 (Nat.add_le_add_right ?_ b)))
  refine Host.le_ncard _ _ (fun x => L.Fq g (H.pt x (i + 1) ∅)) (fun z hz => ?_) fun z _ z' _ h => (Fq_inj h).2.1
  exact ⟨pair_full g ((Finset.mem_filter.1 hz).2 _), mem_Fq.2 ⟨rfl, Host.b_pt.2 (Or.inr rfl)⟩, mem_Fq.2 ⟨rfl, Host.b_pt.2 (Or.inl rfl)⟩⟩

omit F in
/-- a side of `A` and a side of `B` have at most `2^(r+2)` common full facets -/
theorem share_ab (g g' : G) (i : Fin H.nA) (j : Fin H.nB) (T : Set (Set W)) (hT : ∀ F ∈ T, L.Full F ∧ L.lg (g, .a i) ∈ F ∧ L.lg (g', .b j) ∈ F) : T.ncard ≤ 2 ^ (r + 2) := by
  have := (Host.ncard_le (γ := (Bool × Bool) × Finset (Fin r)) T (fun F c => F = L.Fq g (H.pt (if c.1.1 then i else i + 1) (if c.1.2 then j else j + 1) c.2)) (fun F hF => by
    obtain ⟨h1, h2, h3⟩ := hT F hF
    obtain ⟨g'', x, z, J, -, rfl⟩ := (full_iff F).1 h1
    obtain ⟨rfl, k1⟩ := mem_Fq.1 h2
    have k2 := (mem_Fq.1 h3).2
    rcases Host.a_pt.1 k1 with rfl | rfl <;> rcases Host.b_pt.1 k2 with rfl | rfl
    exacts [⟨((true, true), J), rfl⟩, ⟨((true, false), J), rfl⟩, ⟨((false, true), J), rfl⟩, ⟨((false, false), J), rfl⟩]) (fun _ _ _ _ c h1 h2 => h1.trans h2.symm)).2
  refine this.trans (le_of_eq ?_)
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_finset, Fintype.card_fin]
  ring

omit F in
theorem near_a {g : G} {i : Fin H.nA} {w : W} (hw : L.Side w) (ne : w ≠ L.lg (g, .a i)) (h : 2 ^ (r + 2) < L.share (L.lg (g, .a i)) w) : ∃ j, w = L.lg (g, .a j) ∧ (j = i + 1 ∨ j = i - 1) := by
  obtain ⟨g', u, hu, rfl⟩ := hw
  obtain ⟨T, h1, h2, h3⟩ : {F | L.Full F ∧ L.lg (g, .a i) ∈ F ∧ L.lg (g', u) ∈ F}.Nonempty := Set.nonempty_of_ncard_ne_zero (lt_of_le_of_lt (Nat.zero_le _) h).ne'
  obtain ⟨g'', x, z, J, -, rfl⟩ := (full_iff T).1 h1
  obtain ⟨rfl, k1⟩ := mem_Fq.1 h2
  obtain ⟨rfl, k2⟩ := mem_Fq.1 h3
  rcases u with j | j | ⟨j, t⟩ | k | k
  · refine ⟨j, rfl, ?_⟩
    rcases Host.a_pt.1 k1 with q | q <;> rcases Host.a_pt.1 k2 with s | s
    · exact absurd (by rw [← q, ← s]) ne
    · right; rw [← q, s, add_sub_cancel_right]
    · left; rw [← q, s]
    · exact absurd (by rw [add_right_cancel (q.symm.trans s)]) ne
  · exact absurd (share_ab L g' g' i j {F | L.Full F ∧ L.lg (g', .a i) ∈ F ∧ L.lg (g', .b j) ∈ F} fun _ h => h) (not_le.2 h)
  all_goals exact absurd hu id

omit F in
theorem near_b {g : G} {i : Fin H.nB} {w : W} (hw : L.Side w) (ne : w ≠ L.lg (g, .b i)) (h : 2 ^ (r + 2) < L.share (L.lg (g, .b i)) w) : ∃ j, w = L.lg (g, .b j) ∧ (j = i + 1 ∨ j = i - 1) := by
  obtain ⟨g', u, hu, rfl⟩ := hw
  obtain ⟨T, h1, h2, h3⟩ : {F | L.Full F ∧ L.lg (g, .b i) ∈ F ∧ L.lg (g', u) ∈ F}.Nonempty := Set.nonempty_of_ncard_ne_zero (lt_of_le_of_lt (Nat.zero_le _) h).ne'
  obtain ⟨g'', x, z, J, -, rfl⟩ := (full_iff T).1 h1
  obtain ⟨rfl, k1⟩ := mem_Fq.1 h2
  obtain ⟨rfl, k2⟩ := mem_Fq.1 h3
  rcases u with j | j | ⟨j, t⟩ | k | k
  · exact absurd (share_ab L g' g' j i {F | L.Full F ∧ L.lg (g', .b i) ∈ F ∧ L.lg (g', .a j) ∈ F} fun _ h => ⟨h.1, h.2.2, h.2.1⟩) (not_le.2 h)
  · refine ⟨j, rfl, ?_⟩
    rcases Host.b_pt.1 k1 with q | q <;> rcases Host.b_pt.1 k2 with s | s
    · exact absurd (by rw [← q, ← s]) ne
    · right; rw [← q, s, add_sub_cancel_right]
    · left; rw [← q, s]
    · exact absurd (by rw [add_right_cancel (q.symm.trans s)]) ne
  all_goals exact absurd hu id

/-- an automorphism carries a cycle of sides into the cycle of the image of one of its members -/
theorem walk {α : Equiv.Perm W} (hα : IsCombIso P P α) {n n' : ℕ} [NeZero n] [NeZero n'] (hn : 3 ≤ n) {c : Fin n → W} {c' : Fin n' → W} (ci : Function.Injective c) (ci' : Function.Injective c') (cs : ∀ i, L.Side (c i))
    (h1 : ∀ i, 2 ^ (r + 2) < L.share (c i) (c (i + 1))) (h2 : ∀ j w, L.Side w → w ≠ c' j → 2 ^ (r + 2) < L.share (c' j) w → ∃ j', w = c' j' ∧ (j' = j + 1 ∨ j' = j - 1)) {j0 : Fin n'} (h0 : α (c 0) = c' j0) :
    ∃ π : Fin n → Fin n', Function.Injective π ∧ (∀ i, α (c i) = c' (π i)) ∧ ∀ i, π (i + 1) = π i + 1 ∨ π (i + 1) = π i - 1 := by
  have st : ∀ i j, α (c i) = c' j → ∃ j', α (c (i + 1)) = c' j' ∧ (j' = j + 1 ∨ j' = j - 1) := fun i j e => by
    refine h2 j _ ((side_aut L F hα _).2 (cs _)) (fun q => ?_) ?_
    · have := ci (α.injective (q.trans e.symm)); exact one_ne hn (by simpa using this)
    · rw [← e, share_aut L F hα]; exact h1 i
  have ex : ∀ i, ∃ j, α (c i) = c' j := fin_ind hn ⟨j0, h0⟩ fun i ⟨j, e⟩ => by obtain ⟨j', e', -⟩ := st i j e; exact ⟨j', e'⟩
  choose π hπ using ex
  refine ⟨π, fun i i' h => ci (α.injective (by rw [hπ, hπ, h])), hπ, fun i => ?_⟩
  obtain ⟨j', e', h⟩ := st i _ (hπ i)
  rwa [← ci' ((hπ _).symm.trans e')] at h

omit F [Finite W] in
theorem lg_u {g g' : G} {u u' : H.U} (h : L.lg (g, u) = L.lg (g', u')) : g = g' ∧ u = u' := ⟨congrArg Prod.fst (L.inj h), congrArg Prod.snd (L.inj h)⟩

/-- the sides of a polygon `A` go to those of a polygon `A` -/
theorem to_a {α : Equiv.Perm W} (hα : IsCombIso P P α) (g : G) : ∃ g', ∃ π : Fin H.nA → Fin H.nA, Function.Injective π ∧ (∀ i, α (L.lg (g, .a i)) = L.lg (g', .a (π i))) ∧ ∀ i, π (i + 1) = π i + 1 ∨ π (i + 1) = π i - 1 := by
  obtain ⟨g', u, hu, e⟩ := (side_aut L F hα (L.lg (g, .a 0))).2 ⟨g, .a 0, trivial, rfl⟩
  have ia : ∀ g, Function.Injective fun i : Fin H.nA => L.lg (g, .a i) := fun g i j h => Host.U.a.inj (lg_u L h).2
  have ib : ∀ g, Function.Injective fun i : Fin H.nB => L.lg (g, .b i) := fun g i j h => Host.U.b.inj (lg_u L h).2
  rcases u with j | j | ⟨j, t⟩ | k | k
  · exact ⟨g', walk L F hα Host.hA (ia g) (ia g') (fun i => ⟨g, .a i, trivial, rfl⟩) (next_a L F g) (fun j w => near_a L) e⟩
  · exfalso
    obtain ⟨π, inj, -⟩ := walk L F hα Host.hA (ia g) (ib g') (fun i => ⟨g, .a i, trivial, rfl⟩) (next_a L F g) (fun j w => near_b L) e
    have := Fintype.card_le_of_injective π inj
    rw [Fintype.card_fin, Fintype.card_fin] at this
    have f1 := H.f1
    have : H.N + 101 + H.f ≤ H.N + 101 := this
    omega
  all_goals exact absurd hu id

theorem to_b {α : Equiv.Perm W} (hα : IsCombIso P P α) (g : G) : ∃ g', ∃ π : Fin H.nB → Fin H.nB, Function.Injective π ∧ (∀ i, α (L.lg (g, .b i)) = L.lg (g', .b (π i))) ∧ ∀ i, π (i + 1) = π i + 1 ∨ π (i + 1) = π i - 1 := by
  obtain ⟨g', u, hu, e⟩ := (side_aut L F hα (L.lg (g, .b 0))).2 ⟨g, .b 0, trivial, rfl⟩
  have ib : ∀ g, Function.Injective fun i : Fin H.nB => L.lg (g, .b i) := fun g i j h => Host.U.b.inj (lg_u L h).2
  rcases u with j | j | ⟨j, t⟩ | k | k
  · exfalso
    obtain ⟨g'', π, -, h, -⟩ := to_a L F (comb_symm' hα) g'
    have := h j
    rw [← e, α.symm_apply_apply] at this
    cases (lg_u L this).2
  · exact ⟨g', walk L F hα Host.hB (ib g) (ib g') (fun i => ⟨g, .b i, trivial, rfl⟩) (next_b L F g) (fun j w => near_b L) e⟩
  all_goals exact absurd hu id

omit L [Finite W] in
theorem full_col (x : Fin H.nA) : ∃ z, ∀ J, H.valid x z J := by
  have := big2 F (F.col x)
  obtain ⟨z, hz⟩ := Finset.card_pos.1 (lt_of_le_of_lt (Nat.zero_le _) this)
  exact ⟨z, (Finset.mem_filter.1 hz).2⟩

omit F [Finite W] in
/-- `α'` maps the sides of `A` of the host at `v₀` to themselves, in their cyclic order up to a rotation or a reflection, and the sides of `B` in the same way, and the set of the cube forms of this host to itself -/
structure Keeps (α' : Equiv.Perm W) : Prop where
  a : ∃ c, (∀ i, α' (L.lg (1, .a i)) = L.lg (1, .a (c + i))) ∨ ∀ i, α' (L.lg (1, .a i)) = L.lg (1, .a (c - i))
  b : ∃ c, (∀ i, α' (L.lg (1, .b i)) = L.lg (1, .b (c + i))) ∨ ∀ i, α' (L.lg (1, .b i)) = L.lg (1, .b (c - i))
  c : α' '' {w | ∃ i t, w = L.lg (1, .c i t)} = {w | ∃ i t, w = L.lg (1, .c i t)}

/-- SOURCE: "There is a g ∈ G such that s(g)⁻¹α maps the sides of A of the host at v₀ to themselves, in their cyclic order up to a rotation or a reflection, and also the sides of B and the cube forms of this host to themselves."
HAND PROOF. A facet is full if it contains at least four sides and at least `r` cube forms. By (eq:own) it belongs to a vertex `q` of `Q`. At a point of `A` at most two sides are 0, and two only at a vertex; so the full facets are those of the valid pairs, and `α` permutes them. Two consecutive sides have at least `N/4 - b > 2^(r+2)` common full facets, two other sides at most `2^(r+2)`. So `α` carries neighbours to neighbours, and the cycle of the sides of `A` of the host at `v₀` goes into one cycle; it is not one of a polygon `B`, because `n_A > n_B`. An injective map of a cycle that keeps neighbours is a rotation or a reflection. The same holds for `B`, with `α⁻¹`. A full facet that meets both polygons, or a side and a cube form, shows that the images belong to one host `g`.
FIDELITY. The host at `v₀` is the one with the name `1 ∈ G`. `Keeps α'` is the conclusion: the side `i` goes to `c + i` for all `i` or to `c - i` for all `i`, modulo the number of the sides, for `A` and for `B`, and the set of the cube forms of the host is mapped onto itself. The setup is in two structures. `Host r` with `Host.Facts` is a large host: `N = N_* = N₁ = M₁`; the columns are the integers `0..N+100` and `f ≥ 1` non-integers less than `N - 5` in their order, the rows `0..N+100`; `A`, `B` are the polygons with the vertices `(x, x²)`, `(z, z²)`; the vertices of the host are the sides, the cube forms and the caps, as functions on `ℝ² × ℝ² × ℝ^r`;
`Q` is defined by them, its vertices are its extreme points, and `zer q` is the facet of `q`. `Facts` holds, with one bound `b` for all bounded numbers, the parts (b)-(f) of Lemma `lem:facts` (part (a) is in the lists of columns and rows; from (e) only the second sentence is used) and from its proof the sentence that a vertex of `{caps ≥ 0}` is a cell or a point inside an edge of `A × B` ([MF, Step A.e]).
"For large `N_*`" is `2^(r+8)(b+1) ≤ N`. `Large` is the polytope `P`, `d = r + 4`, with the `|G|` large hosts, the action of `G` on them, (eq:own), and the bound `b` for the number of the other facets. These data are hypotheses, as in the text before the steps; this theorem does not prove Lemma `lem:facts` or the construction. `G` need not be finite in the statement. -/
theorem full_facets_and_cycles {α : Equiv.Perm W} (hα : IsCombIso P P α) : ∃ g, L.Keeps ((L.act g)⁻¹ * α) := by
  obtain ⟨g, π, i1, h1, s1⟩ := to_a L F hα 1
  obtain ⟨g', π', i2, h2, s2⟩ := to_b L F hα 1
  obtain ⟨z, hz⟩ := full_col F 0
  have im : ∀ J, L.Full (α '' L.Fq 1 (H.pt 0 z J)) := fun J => (full_aut L F hα _).2 (pair_full 1 (hz J))
  have a0 : ∀ J, L.lg (g, .a (π 0)) ∈ α '' L.Fq 1 (H.pt 0 z J) := fun J => ⟨_, mem_Fq.2 ⟨rfl, Host.a_pt.2 (Or.inl rfl)⟩, h1 0⟩
  obtain rfl : g = g' := by
    obtain ⟨g'', x', z', J', -, e⟩ := (full_iff _).1 (im ∅)
    have q1 := a0 ∅
    have q2 : L.lg (g', .b (π' z)) ∈ α '' L.Fq 1 (H.pt 0 z ∅) := ⟨_, mem_Fq.2 ⟨rfl, Host.b_pt.2 (Or.inl rfl)⟩, h2 z⟩
    rw [e] at q1 q2
    exact (mem_Fq.1 q1).1.trans (mem_Fq.1 q2).1.symm
  have back : ∀ u, (L.act g)⁻¹ (L.lg (g, u)) = L.lg (1, u) := fun u => by
    rw [Equiv.Perm.inv_eq_iff_eq, L.act_lg, mul_one]
  refine ⟨g, ?_, ?_, ?_⟩
  · obtain ⟨c, hc | hc⟩ := rot Host.hA i1 s1
    · exact ⟨c, Or.inl fun i => by rw [Equiv.Perm.mul_apply, h1, back, hc]⟩
    · exact ⟨c, Or.inr fun i => by rw [Equiv.Perm.mul_apply, h1, back, hc]⟩
  · obtain ⟨c, hc | hc⟩ := rot Host.hB i2 s2
    · exact ⟨c, Or.inl fun i => by rw [Equiv.Perm.mul_apply, h2, back, hc]⟩
    · exact ⟨c, Or.inr fun i => by rw [Equiv.Perm.mul_apply, h2, back, hc]⟩
  · refine Set.eq_of_subset_of_ncard_le ?_ (by rw [Set.ncard_image_of_injective _ (Equiv.injective _)]) (Set.toFinite _)
    rintro _ ⟨_, ⟨i, t, rfl⟩, rfl⟩
    obtain ⟨J, hJ⟩ : ∃ J : Finset (Fin r), (.c i t : H.U) ∈ H.zer (H.pt 0 z J) := by
      cases t
      · exact ⟨Finset.univ, Host.cf_pt.2 (Finset.mem_univ i)⟩
      · exact ⟨∅, Host.ct_pt.2 (Finset.notMem_empty i)⟩
    obtain ⟨g', u, hu, e⟩ := (cube_aut L F hα (L.lg (1, .c i t))).2 ⟨1, .c i t, trivial, rfl⟩
    obtain ⟨g'', x', z', J', -, e'⟩ := (full_iff _).1 (im J)
    have q1 := a0 J
    have q2 : L.lg (g', u) ∈ α '' L.Fq 1 (H.pt 0 z J) := ⟨_, mem_Fq.2 ⟨rfl, hJ⟩, e⟩
    rw [e'] at q1 q2
    obtain rfl : g = g' := (mem_Fq.1 q1).1.trans (mem_Fq.1 q2).1.symm
    rcases u with j | j | ⟨j, t'⟩ | k | k
    · exact absurd hu id
    · exact absurd hu id
    · exact ⟨j, t', by rw [Equiv.Perm.mul_apply, e, back]⟩
    all_goals exact absurd hu id

end

/-! ### Steps `st:sides`, `st:cube`, `st:flag` -/
/-- the maps of the sides and of the vertices of one polygon -/
def CM {n : ℕ} [NeZero n] (π γ : Fin n → Fin n) (c : Fin n) : Prop := (∀ i, π i = c + i) ∧ (∀ x, γ x = c + x) ∨ (∀ i, π i = c - i) ∧ ∀ x, γ x = c + 1 - x

theorem cm_ex {n : ℕ} [NeZero n] {c : Fin n} {φ : Fin n → Fin n → Prop} (h : (∀ i, φ i (c + i)) ∨ ∀ i, φ i (c - i)) : ∃ π γ, CM π γ c ∧ ∀ i, φ i (π i) := by
  rcases h with h | h
  · exact ⟨fun i => c + i, fun x => c + x, Or.inl ⟨fun _ => rfl, fun _ => rfl⟩, h⟩
  · exact ⟨fun i => c - i, fun x => c + 1 - x, Or.inr ⟨fun _ => rfl, fun _ => rfl⟩, h⟩

theorem cm_col {n : ℕ} [NeZero n] (hn : 3 ≤ n) {π γ : Fin n → Fin n} {c x x' : Fin n} (h : CM π γ c) (h1 : x' = π x ∨ x' = π x + 1) (h2 : x' = π (x - 1) ∨ x' = π (x - 1) + 1) : x' = γ x := by
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · rw [a] at h1 h2; rw [b]
    exact Host.sub_ne hn h1 (by rwa [← add_sub_assoc] at h2)
  · rw [a] at h1 h2; rw [b]
    refine Host.sub_ne hn (j := c + 1 - x) ?_ ?_
    · rcases h2 with q | q
      · left; rw [q]; abel
      · right; rw [q]; abel
    · rcases h1 with q | q
      · left; rw [q]; abel
      · right; rw [q]; abel

theorem cm_inj {n : ℕ} [NeZero n] {π γ : Fin n → Fin n} {c : Fin n} (h : CM π γ c) : Function.Injective γ := by
  rcases h with ⟨-, b⟩ | ⟨-, b⟩ <;> intro x y e <;> rw [b, b] at e
  · exact add_left_cancel e
  · exact sub_right_injective e

/-- the first and the last vertex are kept as a set, and the order is not reversed: then nothing moves -/
theorem cm_fix {n : ℕ} [NeZero n] (hn : 3 ≤ n) {π γ : Fin n → Fin n} {c : Fin n} (h : CM π γ c) (hE : ∀ x, x = 0 ∨ x + 1 = 0 → γ x = 0 ∨ γ x + 1 = 0) (rev : ¬ ∀ x, γ x + x + 1 = 0) : ∀ i, π i = i := by
  have t1 := one_ne hn
  have t2 := two_ne hn
  have e0 := hE 0 (Or.inl rfl)
  have e1 := hE (-1) (Or.inr (by abel))
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · rw [b, add_zero] at e0
    rw [b] at e1
    rcases e0 with q | q
    · intro i; rw [a, q, zero_add]
    · exfalso
      obtain rfl : c = -1 := eq_neg_of_add_eq_zero_left q
      rcases e1 with r | r
      · exact t2 (by have := congrArg Neg.neg r; simpa [neg_add] using this)
      · exact t1 (by have := congrArg Neg.neg r; simpa using this)
  · exfalso
    rw [b, sub_zero] at e0
    rw [b, sub_neg_eq_add] at e1
    rcases e0 with q | q
    · rw [q, zero_add] at e1
      exact e1.elim t1 t2
    · exact rev fun x => by rw [b, ← q]; abel

theorem perm_iff {β : Type} [Finite β] {σ : β → β} (inj : Function.Injective σ) {p : β → Prop} (h : ∀ x, p x → p (σ x)) (x : β) (hx : p (σ x)) : p x := by
  have i2 : Function.Injective fun y : {y // p y} => (⟨σ y.1, h _ y.2⟩ : {y // p y}) := fun y z e => Subtype.ext (inj (congrArg Subtype.val e))
  obtain ⟨y, hy⟩ := Finite.surjective_of_injective i2 ⟨σ x, hx⟩
  rw [← inj (congrArg Subtype.val hy)]; exact y.2

/-- the vertex number 99 of the reversed order -/
theorem rev_col {x0 y : Fin H.nA} (h0 : H.xs x0 = H.N + 1) (h : y + x0 + 1 = 0) : H.xs y ≤ 100 := by
  have v1 : y.val + x0.val + 1 = H.nA := by
    have e : y + 1 = -x0 := eq_neg_of_add_eq_zero_left (by rw [← h]; abel)
    have m : (y.val + x0.val + 1) % H.nA = 0 := by
      have := congrArg Fin.val h
      rw [Fin.val_add, Fin.val_add, val1 Host.hA, Nat.mod_add_mod] at this
      simpa using this
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero m
    have := y.2; have := x0.2
    have hk1 : k = 1 := by
      rcases k with _ | _ | k
      · omega
      · rfl
      · exfalso; have : H.nA * (k + 1 + 1) = H.nA * k + 2 * H.nA := by ring
        omega
    rw [hk, hk1, mul_one]
  have up : (Finset.Ioi x0).card ≤ (Finset.Icc (H.N + 2) (H.N + 100)).card := by
    have ex : ∀ j ∈ Finset.Ioi x0, ∃ k : ℕ, k ∈ Finset.Icc (H.N + 2) (H.N + 100) ∧ H.xs j = k := fun j hj => by
      have lt := H.mono (Finset.mem_Ioi.1 hj)
      rw [h0] at lt
      rcases H.non j with ⟨k, k1, k2⟩ | q
      · refine ⟨k, Finset.mem_Icc.2 ⟨?_, k1⟩, k2⟩
        rw [k2] at lt; have : H.N + 1 < k := by exact_mod_cast lt
        omega
      · linarith
    choose! κ κ1 κ2 using ex
    exact Finset.card_le_card_of_injOn κ κ1 fun i hi j hj e => H.mono.injective (by rw [κ2 i hi, κ2 j hj, e])
  rw [Fin.card_Ioi, Nat.card_Icc] at up
  by_contra q
  push Not at q
  have lo : (Finset.range 101).card ≤ (Finset.Iio y).card := by
    have ex : ∀ k ∈ Finset.range 101, ∃ i, i ∈ Finset.Iio y ∧ H.xs i = k := fun k hk => by
      have hk := Finset.mem_range.1 hk
      obtain ⟨i, hi⟩ := H.int k (by omega)
      refine ⟨i, Finset.mem_Iio.2 (H.mono.lt_iff_lt.1 (lt_of_le_of_lt ?_ q)), hi⟩
      rw [hi]; exact_mod_cast (by omega : k ≤ 100)
    choose! κ κ1 κ2 using ex
    exact Finset.card_le_card_of_injOn κ κ1 fun i hi j hj e => by have := κ2 i hi; rw [e, κ2 j hj] at this; exact_mod_cast this.symm
  rw [Fin.card_Iio, Finset.card_range] at lo
  omega

theorem rev_row {x0 y : Fin H.nB} (h0 : H.zs x0 = H.N + 1) (h : y + x0 + 1 = 0) : H.zs y ≤ 100 := by
  have h0 : x0.val = H.N + 1 := by
    have h0 : (x0.val : ℝ) = H.N + 1 := h0
    exact_mod_cast h0
  have m : (y.val + x0.val + 1) % H.nB = 0 := by
    have := congrArg Fin.val h
    rw [Fin.val_add, Fin.val_add, val1 Host.hB, Nat.mod_add_mod] at this
    simpa using this
  have e : H.nB = H.N + 101 := rfl
  rw [h0] at m
  have m : (y.val + (H.N + 1) + 1) % (H.N + 101) = 0 := m
  have := y.2
  show (y.val : ℝ) ≤ 100
  have : y.val ≤ 100 := by
    by_contra q
    push Not at q
    have : (y.val + (H.N + 1) + 1) % (H.N + 101) = y.val + (H.N + 1) + 1 - (H.N + 101) := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  exact_mod_cast this

section

variable [Finite W] (F : H.Facts b) (L)

include F

/-- SOURCE: "α' fixes each side."
HAND PROOF. `α'` permutes the columns and the rows, so the cells, and takes full facets at a cell to full facets at the image cell. So a cell and its image are both empty or both not empty. By (c) the first and the last column are the only ones without an empty cell; so all columns are fixed or their order is reversed. The reversal takes the column `N + 1` to the column with the number at most 99, whose `x` is at most 100. The first has at least `N/2 - b` empty cells, the second at most `b`. So the order is not reversed. The rows go in the same way.
FIDELITY. `α'` is any automorphism with the property `Keeps` of Step `st:cycles`; the sides are those of `A` and of `B` of the host at `v₀`. The setup is in two structures. `Host r` with `Host.Facts` is a large host: `N = N_* = N₁ = M₁`; the columns are the integers `0..N+100` and `f ≥ 1` non-integers less than `N - 5` in their order, the rows `0..N+100`; `A`, `B` are the polygons with the vertices `(x, x²)`, `(z, z²)`; the vertices of the host are the sides, the cube forms and the caps, as functions on `ℝ² × ℝ² × ℝ^r`;
`Q` is defined by them, its vertices are its extreme points, and `zer q` is the facet of `q`. `Facts` holds, with one bound `b` for all bounded numbers, the parts (b)-(f) of Lemma `lem:facts` (part (a) is in the lists of columns and rows; from (e) only the second sentence is used) and from its proof the sentence that a vertex of `{caps ≥ 0}` is a cell or a point inside an edge of `A × B` ([MF, Step A.e]).
"For large `N_*`" is `2^(r+8)(b+1) ≤ N`. `Large` is the polytope `P`, `d = r + 4`, with the `|G|` large hosts, the action of `G` on them, (eq:own), and the bound `b` for the number of the other facets. These data are hypotheses, as in the text before the steps; this theorem does not prove Lemma `lem:facts` or the construction. `G` need not be finite in the statement. -/
theorem sides_fixed {α' : Equiv.Perm W} (hα : IsCombIso P P α') (K : L.Keeps α') : (∀ i, α' (L.lg (1, .a i)) = L.lg (1, .a i)) ∧ ∀ j, α' (L.lg (1, .b j)) = L.lg (1, .b j) := by
  obtain ⟨c, hc⟩ := K.a
  obtain ⟨c', hc'⟩ := K.b
  obtain ⟨π, γ, M, h1⟩ := cm_ex (φ := fun i j => α' (L.lg (1, .a i)) = L.lg (1, .a j)) hc
  obtain ⟨π', γ', M', h2⟩ := cm_ex (φ := fun i j => α' (L.lg (1, .b i)) = L.lg (1, .b j)) hc'
  have i1 := cm_inj M
  have i2 := cm_inj M'
  -- the cells
  have cell : ∀ x z, ¬ H.emp x z → ¬ H.emp (γ x) (γ' z) := fun x z h => by
    unfold Host.emp at h ⊢
    push Not at h ⊢
    obtain ⟨J, hJ⟩ := h
    obtain ⟨g'', x', z', J', hJ', e⟩ := (full_iff _).1 ((full_aut L F hα _).2 (pair_full (L := L) 1 hJ))
    have m : ∀ u u', H.fn u (H.pt x z J) = 0 → α' (L.lg (1, u)) = L.lg (1, u') → H.fn u' (H.pt x' z' J') = 0 := fun u u' hu hu' => by
      have : L.lg (1, u') ∈ α' '' L.Fq 1 (H.pt x z J) := ⟨_, mem_Fq.2 ⟨rfl, hu⟩, hu'⟩
      rw [e] at this; exact (mem_Fq.1 this).2
    have ex : x' = γ x := cm_col Host.hA M (Host.a_pt.1 (m _ _ (Host.a_pt.2 (Or.inl rfl)) (h1 x))) (Host.a_pt.1 (m _ _ (Host.a_pt.2 (Or.inr (by abel))) (h1 (x - 1))))
    have ez : z' = γ' z := cm_col Host.hB M' (Host.b_pt.1 (m _ _ (Host.b_pt.2 (Or.inl rfl)) (h2 z))) (Host.b_pt.1 (m _ _ (Host.b_pt.2 (Or.inr (by abel))) (h2 (z - 1))))
    exact ⟨J', by rw [← ex, ← ez]; exact hJ'⟩
  have cell' : ∀ x z, H.emp x z → H.emp (γ x) (γ' z) := fun x z h => by
    by_contra q
    exact perm_iff (σ := fun p : Fin H.nA × Fin H.nB => (γ p.1, γ' p.2)) (fun p q e => Prod.ext (i1 (congrArg Prod.fst e)) (i2 (congrArg Prod.snd e))) (p := fun p => ¬ H.emp p.1 p.2) (fun p => cell p.1 p.2) (x, z) q h
  have s1 := Finite.surjective_of_injective i1
  have s2 := Finite.surjective_of_injective i2
  have B1 := big1 F
  have p : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  have big : 4 * b < H.N := by nlinarith
  have fa : ∀ i, π i = i := by
    refine cm_fix Host.hA M (fun x hx => ?_) fun rv => ?_
    · by_contra q
      push Not at q
      obtain ⟨z, hz⟩ := F.c2A _ q.1 q.2
      obtain ⟨z, rfl⟩ := s2 z
      exact cell x z (F.c1A x hx z) hz
    · obtain ⟨x0, h0⟩ := H.int (H.N + 1) (by omega)
      have h0 : H.xs x0 = H.N + 1 := by rw [h0]; push_cast; ring
      have a1 := F.c3A x0 h0
      have a2 := F.c4A (γ x0) (rev_col h0 (rv x0))
      have a3 : (Finset.univ.filter fun z => H.emp x0 z).card ≤ (Finset.univ.filter fun z => H.emp (γ x0) z).card :=
        Finset.card_le_card_of_injOn γ' (fun z hz => by simpa using cell' x0 z (by simpa using hz)) fun z _ z' _ e => i2 e
      omega
  have fb : ∀ i, π' i = i := by
    refine cm_fix Host.hB M' (fun x hx => ?_) fun rv => ?_
    · by_contra q
      push Not at q
      obtain ⟨z, hz⟩ := F.c2B _ q.1 q.2
      obtain ⟨z, rfl⟩ := s1 z
      exact cell z x (F.c1B x hx z) hz
    · let x0 : Fin H.nB := ⟨H.N + 1, by show H.N + 1 < H.N + 101; omega⟩
      have h0 : H.zs x0 = H.N + 1 := by show ((H.N + 1 : ℕ) : ℝ) = _; push_cast; ring
      have a1 := F.c3B x0 h0
      have a2 := F.c4B (γ' x0) (rev_row h0 (rv x0))
      have a3 : (Finset.univ.filter fun z => H.emp z x0).card ≤ (Finset.univ.filter fun z => H.emp z (γ' x0)).card :=
        Finset.card_le_card_of_injOn γ (fun z hz => by simpa using cell' z x0 (by simpa using hz)) fun z _ z' _ e => i1 e
      omega
  exact ⟨fun i => by rw [h1, fa], fun j => by rw [h2, fb]⟩

/-- if the sides are fixed, the full facets at a cell are permuted -/
theorem at_cell {α' : Equiv.Perm W} (hα : IsCombIso P P α') (h1 : ∀ i, α' (L.lg (1, .a i)) = L.lg (1, .a i)) (h2 : ∀ j, α' (L.lg (1, .b j)) = L.lg (1, .b j)) {x z J} (h : H.valid x z J) :
    ∃ J', H.valid x z J' ∧ α' '' L.Fq 1 (H.pt x z J) = L.Fq 1 (H.pt x z J') := by
  obtain ⟨g'', x', z', J', hJ', e⟩ := (full_iff _).1 ((full_aut L F hα _).2 (pair_full (L := L) 1 h))
  have m : ∀ u, H.fn u (H.pt x z J) = 0 → α' (L.lg (1, u)) = L.lg (1, u) → 1 = g'' ∧ H.fn u (H.pt x' z' J') = 0 := fun u hu hu' => by
    have : L.lg (1, u) ∈ α' '' L.Fq 1 (H.pt x z J) := ⟨_, mem_Fq.2 ⟨rfl, hu⟩, hu'⟩
    rw [e] at this; exact mem_Fq.1 this
  obtain ⟨rfl, k1⟩ := m _ (Host.a_pt.2 (Or.inl rfl)) (h1 x)
  have k2 := (m _ (Host.a_pt.2 (Or.inr (by abel))) (h1 (x - 1))).2
  have k3 := (m _ (Host.b_pt.2 (Or.inl rfl)) (h2 z)).2
  have k4 := (m _ (Host.b_pt.2 (Or.inr (by abel))) (h2 (z - 1))).2
  obtain rfl := Host.sub_ne Host.hA (Host.a_pt.1 k1) (Host.a_pt.1 k2)
  obtain rfl := Host.sub_ne Host.hB (Host.b_pt.1 k3) (Host.b_pt.1 k4)
  exact ⟨J', hJ', e⟩

/-- SOURCE: "α' fixes each cube form."
HAND PROOF. By Step `st:sides` `α'` permutes the full facets at each cell. At the cell `σ_i` of (e) they belong to the levels `J ∋ i`, and `1 - s_i` is the only cube form on all of them. So `α'` fixes `1 - s_i`. At a cell that is valid at all levels `α'` permutes the full facets that do not contain `1 - s_i`; they belong to the levels without `i`, and `s_i` is the only cube form on all of them. So `α'` fixes `s_i`.
FIDELITY. `c i true` is `s_i` and `c i false` is `1 - s_i`, of the host at `v₀`. The setup is in two structures. `Host r` with `Host.Facts` is a large host: `N = N_* = N₁ = M₁`; the columns are the integers `0..N+100` and `f ≥ 1` non-integers less than `N - 5` in their order, the rows `0..N+100`; `A`, `B` are the polygons with the vertices `(x, x²)`, `(z, z²)`; the vertices of the host are the sides, the cube forms and the caps, as functions on `ℝ² × ℝ² × ℝ^r`;
`Q` is defined by them, its vertices are its extreme points, and `zer q` is the facet of `q`. `Facts` holds, with one bound `b` for all bounded numbers, the parts (b)-(f) of Lemma `lem:facts` (part (a) is in the lists of columns and rows; from (e) only the second sentence is used) and from its proof the sentence that a vertex of `{caps ≥ 0}` is a cell or a point inside an edge of `A × B` ([MF, Step A.e]).
"For large `N_*`" is `2^(r+8)(b+1) ≤ N`. `Large` is the polytope `P`, `d = r + 4`, with the `|G|` large hosts, the action of `G` on them, (eq:own), and the bound `b` for the number of the other facets. These data are hypotheses, as in the text before the steps; this theorem does not prove Lemma `lem:facts` or the construction. `G` need not be finite in the statement. -/
theorem cube_fixed {α' : Equiv.Perm W} (hα : IsCombIso P P α') (K : L.Keeps α') : ∀ i t, α' (L.lg (1, .c i t)) = L.lg (1, .c i t) := by
  obtain ⟨h1, h2⟩ := sides_fixed L F hα K
  have hs : ∀ w w', α' w = w' → α'.symm w' = w := fun w w' h => by rw [← h, α'.symm_apply_apply]
  -- each full facet at a cell is the image of one at the same cell
  have pre : ∀ x z J, H.valid x z J → ∃ J0, H.valid x z J0 ∧ L.Fq 1 (H.pt x z J) = α' '' L.Fq 1 (H.pt x z J0) := fun x z J h => by
    obtain ⟨J0, v0, e⟩ := at_cell L F (comb_symm' hα) (fun i => hs _ _ (h1 i)) (fun j => hs _ _ (h2 j)) h
    exact ⟨J0, v0, by rw [← e, Equiv.image_symm_image]⟩
  have im : ∀ i t, ∃ i' t', α' (L.lg (1, .c i t)) = L.lg (1, .c i' t') := fun i t => by
    have : α' (L.lg (1, .c i t)) ∈ α' '' {w | ∃ i t, w = L.lg (1, .c i t)} := ⟨_, ⟨i, t, rfl⟩, rfl⟩
    rw [K.c] at this; exact this
  have cf : ∀ i, α' (L.lg (1, .c i false)) = L.lg (1, .c i false) := fun i => by
    obtain ⟨x, z, hv⟩ := F.e i
    obtain ⟨i', t', e⟩ := im i false
    have all : ∀ J, i ∈ J → H.fn (.c i' t') (H.pt x z J) = 0 := fun J hJ => by
      obtain ⟨J0, v0, e0⟩ := pre x z J ((hv J).2 hJ)
      have : L.lg (1, .c i' t') ∈ L.Fq 1 (H.pt x z J) := by
        rw [e0, ← e]; exact ⟨_, mem_Fq.2 ⟨rfl, Host.cf_pt.2 ((hv J0).1 v0)⟩, rfl⟩
      exact (mem_Fq.1 this).2
    cases t'
    · obtain rfl := Finset.mem_singleton.1 (Host.cf_pt.1 (all {i} (Finset.mem_singleton_self i)))
      exact e
    · exact absurd (Finset.mem_univ i') (Host.ct_pt.1 (all Finset.univ (Finset.mem_univ i)))
  intro i t
  cases t
  · exact cf i
  · obtain ⟨z, hv⟩ := full_col F 0
    obtain ⟨i', t', e⟩ := im i true
    have all : ∀ J, i ∉ J → H.fn (.c i' t') (H.pt 0 z J) = 0 := fun J hJ => by
      obtain ⟨J0, v0, e0⟩ := pre 0 z J (hv J)
      have n0 : i ∉ J0 := fun q => hJ (by
        have : L.lg (1, .c i false) ∈ L.Fq 1 (H.pt 0 z J) := by rw [e0]; exact ⟨_, mem_Fq.2 ⟨rfl, Host.cf_pt.2 q⟩, cf i⟩
        exact Host.cf_pt.1 (mem_Fq.1 this).2)
      have : L.lg (1, .c i' t') ∈ L.Fq 1 (H.pt 0 z J) := by
        rw [e0, ← e]; exact ⟨_, mem_Fq.2 ⟨rfl, Host.ct_pt.2 n0⟩, rfl⟩
      exact (mem_Fq.1 this).2
    cases t'
    · exact absurd (Host.cf_pt.1 (all ∅ (Finset.notMem_empty i))) (Finset.notMem_empty i')
    · have := Host.ct_pt.1 (all (Finset.univ.erase i) (Finset.notMem_erase i _))
      obtain rfl : i' = i := by
        by_contra q; exact this (Finset.mem_erase.2 ⟨q, Finset.mem_univ _⟩)
      exact e

/-- SOURCE: "α' is the identity."
HAND PROOF. At the cell `(0, 1)` and the level `∅` all caps are positive, by (f). So the pair is valid, and its facet contains only sides and cube forms. `α'` fixes them by the two steps before.
FIDELITY. `α' = 1` as a permutation of the vertices. The setup is in two structures. `Host r` with `Host.Facts` is a large host: `N = N_* = N₁ = M₁`; the columns are the integers `0..N+100` and `f ≥ 1` non-integers less than `N - 5` in their order, the rows `0..N+100`; `A`, `B` are the polygons with the vertices `(x, x²)`, `(z, z²)`; the vertices of the host are the sides, the cube forms and the caps, as functions on `ℝ² × ℝ² × ℝ^r`;
`Q` is defined by them, its vertices are its extreme points, and `zer q` is the facet of `q`. `Facts` holds, with one bound `b` for all bounded numbers, the parts (b)-(f) of Lemma `lem:facts` (part (a) is in the lists of columns and rows; from (e) only the second sentence is used) and from its proof the sentence that a vertex of `{caps ≥ 0}` is a cell or a point inside an edge of `A × B` ([MF, Step A.e]).
"For large `N_*`" is `2^(r+8)(b+1) ≤ N`. `Large` is the polytope `P`, `d = r + 4`, with the `|G|` large hosts, the action of `G` on them, (eq:own), and the bound `b` for the number of the other facets. These data are hypotheses, as in the text before the steps; this theorem does not prove Lemma `lem:facts` or the construction. `G` need not be finite in the statement. -/
theorem flag_fixed {α' : Equiv.Perm W} (hα : IsCombIso P P α') (K : L.Keeps α') : α' = 1 := by
  obtain ⟨h1, h2⟩ := sides_fixed L F hα K
  have h3 := cube_fixed L F hα K
  have := Fintype.ofFinite W
  have B1 := big1 F
  have p : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  have big : 1 < H.N := by nlinarith
  obtain ⟨x, hx⟩ := H.int 0 (Nat.zero_le _)
  let z : Fin H.nB := ⟨1, by show 1 < H.N + 101; omega⟩
  have hz : H.zs z = 1 := by show ((1 : ℕ) : ℝ) = 1; norm_num
  obtain ⟨c1, c2⟩ := F.f x z (by rw [hx]; norm_num) (by rw [hz]; norm_num) (by rw [hz]; exact_mod_cast big) ∅
  have v : H.valid x z ∅ := fun u => by
    rcases u with i | j | ⟨i, _ | _⟩ | k | k
    · exact sd_vt_nonneg H.mono Host.hA i x
    · exact sd_vt_nonneg Host.zs_mono Host.hB j z
    · show (0 : ℝ) ≤ 1 - if i ∈ (∅ : Finset (Fin r)) then 1 else 0
      rw [ite_eq_right (Finset.notMem_empty i)]; norm_num
    · show (0 : ℝ) ≤ if i ∈ (∅ : Finset (Fin r)) then 1 else 0
      rw [ite_eq_right (Finset.notMem_empty i)]
    · exact (c1 k).le
    · exact (c2 k).le
  refine PT4.Kl.fix_facet L.poly (fac_pt (L := L) 1 v) hα ?_
  rintro _ ⟨u, hu, rfl⟩
  have hu : H.fn u (H.pt x z ∅) = 0 := hu
  rcases u with i | j | ⟨i, t⟩ | k | k
  · exact h1 i
  · exact h2 j
  · exact h3 i t
  · exact absurd hu (c1 k).ne'
  · exact absurd hu (c2 k).ne'

end

end Large

end PL.N2.Ex
