/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.NamelessSpaces.StepExact

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: the vertices of the polytope that belongs to a large host, in Section 4.1. Written from the Lean proof.

Let AB be the product of the two polygons, and let Q' be the part of AB on which all caps that do not depend on the level are >= 0. The condition Sep says that two different caps are not both negative at one cell or at two neighbouring cells, and that one is positive at a cell where the other one is negative.
Sep.nod. Suppose that two caps are negative at a point of AB. The set of the points of AB at which both are <= 0 is compact. An extreme point of a suitable part of it is on at least three sides, so it is a cell or inside an edge of AB (sides3). At a point inside an edge a cap is the weighted mean of its values at the two ends (capA, capB). So each of the caps is negative at one of the ends, against Sep.
Sep.on. Let q be a vertex of Q'. If it is on at least three sides, it is a cell or inside an edge. If not, there is a direction in which the sides that are 0 at q stay 0. At most one cap is 0 at q in an essential way by Sep.nod, and a small move in this direction or against it (mv) stays in Q'. So q is not a vertex.
ex_edge. At a vertex inside an edge some cap is 0, because otherwise a move along the edge is possible. The cap is not constant 0 along the edge, so it is negative at one of the two ends.
Sep.only and Sep.one. By Sep the cap that is 0 there is the only one. Two vertices inside one edge would belong to caps with holes at the ends of the edge; by Sep it is one cap, and an affine function that is not constant has one zero on the edge.
Sep.few. A vertex at which a cap k is 0 is a cell at which k is <= 0, or it is inside one of the four edges at such a cell. So there are at most 5c such vertices if k is <= 0 at no more than c cells.

=== STATEMENTS
* Sep.nod : Under the condition Sep no point of the product of the two polygons has two different negative caps.
* Sep.on : Under the condition Sep each vertex of Q' is a cell or a point inside an edge of the product of the two polygons.
* ex_edge : At a vertex of Q' inside an edge some cap is 0, and it is negative at one of the ends of the edge.
* Sep.one : Under the condition Sep there is at most one vertex of Q' inside each edge.
* Sep.few : Under the condition Sep a cap that is <= 0 at no more than c cells is 0 at no more than 5c vertices of Q'.
* window : Let p be a point of the polygon with the vertices (x_i, x_i^2) that is not above the chord from the vertex a to the vertex b, a < b. An affine function that is positive at the vertices a, .., b is positive at p.
-/

/-! # Nameless spaces: fact lattice

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PL.N2.Ex

open scoped Classical

/-- the affine function `a X + b x + c Z + d z + e` on the plane pair with the coordinates `(x, X), (z, Z)` -/
noncomputable def af (a b c d e : ℝ) : Pl →ᵃ[ℝ] ℝ where
  toFun p := a * p.1.2 + b * p.1.1 + c * p.2.2 + d * p.2.1 + e
  linear :=
    { toFun := fun p => a * p.1.2 + b * p.1.1 + c * p.2.2 + d * p.2.1
      map_add' := fun p q => by simp only [Prod.fst_add, Prod.snd_add]; ring
      map_smul' := fun t p => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring }
  map_vadd' p v := by
    show a * (v + p).1.2 + b * (v + p).1.1 + c * (v + p).2.2 + d * (v + p).2.1 + e = (a * v.1.2 + b * v.1.1 + c * v.2.2 + d * v.2.1) + _
    simp only [Prod.fst_add, Prod.snd_add]; ring

theorem af_apply (a b c d e : ℝ) (p : Pl) : af a b c d e p = a * p.1.2 + b * p.1.1 + c * p.2.2 + d * p.2.1 + e := rfl

theorem aff_add (g : Pl →ᵃ[ℝ] ℝ) (q d : Pl) (ε : ℝ) : g (q + ε • d) = g q + ε * g.linear d := by
  have := g.map_vadd q (ε • d)
  rw [vadd_eq_add, vadd_eq_add, add_comm (ε • d) q, map_smul, smul_eq_mul] at this
  rw [this]; ring

/-- a small move -/
theorem mv {ι : Type} [Finite ι] (g : ι → Pl →ᵃ[ℝ] ℝ) {q : Pl} (hq : ∀ i, 0 ≤ g i q) (d : Pl) (hd : ∀ i, g i q = 0 → 0 ≤ (g i).linear d) : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ i, 0 ≤ g i (q + ε • d) := by
  refine Filter.eventually_all.2 fun i => ?_
  rcases (hq i).eq_or_lt with h | h
  · filter_upwards [self_mem_nhdsWithin] with ε e0
    rw [aff_add, ← h, zero_add]; exact mul_nonneg (le_of_lt e0) (hd i h.symm)
  · have : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < g i q + ε * (g i).linear d := by
      refine Filter.Tendsto.eventually_const_lt (u := 0) (v := g i q + 0 * (g i).linear d) (by simpa using h) ?_
      exact tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto (by fun_prop) 0)
    filter_upwards [this] with ε e
    rw [aff_add]; exact e.le

theorem dir {ι : Type} (g : ι → Pl →ᵃ[ℝ] ℝ) (S : Finset ι) (hS : S.card < 4) : ∃ d : Pl, d ≠ 0 ∧ ∀ i ∈ S, (g i).linear d = 0 := by
  let F : Pl →ₗ[ℝ] (S → ℝ) := LinearMap.pi fun i => (g i.1).linear
  have : LinearMap.ker F ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    rw [Module.finrank_pi, Fintype.card_coe, Module.finrank_prod, Module.finrank_prod, Module.finrank_self]; omega)
  obtain ⟨d, hd, d0⟩ := (Submodule.ne_bot_iff _).1 this
  exact ⟨d, d0, fun i hi => congrFun (LinearMap.mem_ker.1 hd) ⟨i, hi⟩⟩

/-- an extreme point cannot be moved in both directions -/
theorem ext_dir {ι : Type} [Finite ι] (g : ι → Pl →ᵃ[ℝ] ℝ) {q : Pl} (hq : q ∈ Set.extremePoints ℝ {p | ∀ i, 0 ≤ g i p}) {d : Pl} (d0 : d ≠ 0) : ∃ i, g i q = 0 ∧ (g i).linear d ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨m, ext⟩ := mem_extremePoints_iff_left.1 hq
  have e1 := mv g m d fun i hi => (h i hi).ge
  have e2 := mv g m (-d) fun i hi => by rw [map_neg, h i hi, neg_zero]
  obtain ⟨ε, ⟨a, b⟩, e0⟩ := ((e1.and e2).and self_mem_nhdsWithin).exists
  have e0 : 0 < ε := e0
  have := ext _ a _ b ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
  exact (smul_ne_zero e0.ne' d0) (by simpa using this)

section

variable {n : ℕ} [NeZero n] {x : Fin n → ℝ} (hx : StrictMono x) (hn : 3 ≤ n)

include hx hn

/-- the last index -/
def lst (n : ℕ) [NeZero n] : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩

omit hx in
theorem lst_succ : lst n + 1 = 0 := by
  ext
  rw [Fin.val_add, val1 hn]
  show (n - 1 + 1) % n = 0
  rw [Nat.sub_add_cancel (by omega), Nat.mod_self]

omit hx in
theorem succ_ne {i : Fin n} (h : i.val + 1 < n) : i + 1 ≠ 0 := fun q => by have := last_val q hn; omega

theorem above {p : ℝ × ℝ} (hp : p ∈ Pg x) : ∃ i : Fin n, i + 1 ≠ 0 ∧ x i ≤ p.1 ∧ p.1 ≤ x (i + 1) := by
  have l0 := lst_succ hn
  have up : p.2 - (x (lst n) + x 0) * p.1 + x (lst n) * x 0 ≤ 0 := by
    have := hp (lst n); unfold sd at this; rw [ite_eq_left l0, l0] at this; linarith
  have lo : ∀ i : Fin n, i + 1 ≠ 0 → 0 ≤ p.2 - (x i + x (i + 1)) * p.1 + x i * x (i + 1) := fun i hi => by
    have := hp i; unfold sd at this; rw [ite_eq_right hi] at this; linarith
  have h0 : (0 : Fin n) + 1 ≠ 0 := succ_ne hn (by show 0 + 1 < n; omega)
  let l' : Fin n := ⟨n - 2, by omega⟩
  have hl' : l' + 1 = lst n := by ext; rw [succ_val (succ_ne hn (by show n - 2 + 1 < n; omega)) hn]; show n - 2 + 1 = n - 1; omega
  have a := lo 0 h0
  have b := lo l' (by rw [hl']; intro q; have := congrArg Fin.val q; simp [lst] at this; omega)
  rw [hl'] at b
  have m1 : x (0 + 1) < x (lst n) := hx (Fin.lt_def.2 (by rw [succ_val h0 hn]; show 0 + 1 < n - 1; omega))
  have m2 : x 0 < x l' := hx (Fin.lt_def.2 (by show 0 < n - 2; omega))
  have g0 : x 0 ≤ p.1 := by
    by_contra q; push Not at q
    nlinarith [mul_pos (sub_pos.2 m1) (sub_pos.2 q)]
  have g1 : p.1 ≤ x (lst n) := by
    by_contra q; push Not at q
    nlinarith [mul_pos (sub_pos.2 m2) (sub_pos.2 q)]
  -- the last column with x i ≤ p.1
  by_contra H
  push Not at H
  have all : ∀ k : ℕ, ∀ hk : k < n, x ⟨k, hk⟩ ≤ p.1 := fun k => by
    induction k with
    | zero => intro hk; exact g0
    | succ k ih => intro hk
                   have := H ⟨k, by omega⟩ (succ_ne hn hk) (ih _)
                   have e : (⟨k, by omega⟩ : Fin n) + 1 = ⟨k + 1, hk⟩ := by ext; exact succ_val (succ_ne hn hk) hn
                   rw [e] at this; exact this.le
  have e := H l' (by rw [hl']; intro q; have := congrArg Fin.val q; simp [lst] at this; omega) (all _ _)
  rw [hl'] at e; linarith

/-- the convex set over a window: a point of the polygon under the chord between the vertices `a` and `b`; an affine function that is positive at the vertices `a, ..., b` is positive there -/
theorem window {a b : Fin n} (ab : a < b) {p : ℝ × ℝ} (hp : p ∈ Pg x) (hc : p.2 - (x a + x b) * p.1 + x a * x b ≤ 0) (G : ℝ × ℝ → ℝ) (hG : ∀ s t : ℝ, s + t = 1 → ∀ p q, G (s • p + t • q) = s * G p + t * G q)
    (pos : ∀ k, a ≤ k → k ≤ b → 0 < G (vt x k)) : 0 < G p := by
  obtain ⟨i, i0, h1, h2⟩ := above hx hn hp
  have lt : x i < x (i + 1) := hx (Fin.lt_def.2 (by rw [succ_val i0 hn]; omega))
  have xab := hx ab
  have lo : 0 ≤ p.2 - (x i + x (i + 1)) * p.1 + x i * x (i + 1) := by
    have := hp i; unfold sd at this; rw [ite_eq_right i0] at this; linarith
  -- the chord function at the two ends
  set c : ℝ → ℝ := fun u => (u - x a) * (u - x b) with hc'
  have key : (x (i + 1) - p.1) * c (x i) + (p.1 - x i) * c (x (i + 1)) ≤ 0 := by
    have : (x (i + 1) - p.1) * c (x i) + (p.1 - x i) * c (x (i + 1)) = (x (i + 1) - x i) * ((p.2 - (x a + x b) * p.1 + x a * x b) - (p.2 - (x i + x (i + 1)) * p.1 + x i * x (i + 1))) := by simp only [hc']; ring
    rw [this]; exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  -- if one end is the point
  have cpos : ∀ k, ¬ (a ≤ k ∧ k ≤ b) → 0 < c (x k) := fun k hk => by
    rcases lt_or_ge k a with q | q
    · have := hx q; exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    · have q' : b < k := lt_of_not_ge fun h => hk ⟨q, h⟩
      have := hx q'; exact mul_pos (by linarith) (by linarith)
  have both : (a ≤ i ∧ i ≤ b) ∧ (a ≤ i + 1 ∧ i + 1 ≤ b) ∨ (p.1 = x i ∧ a ≤ i ∧ i ≤ b) ∨ (p.1 = x (i + 1) ∧ a ≤ i + 1 ∧ i + 1 ≤ b) := by
    have sv := succ_val i0 hn
    have nn : ∀ k, ¬ (a < k ∧ k < b) → 0 ≤ c (x k) := fun k hk => by
      by_cases h : a ≤ k ∧ k ≤ b
      · rcases h.1.eq_or_lt with e | e
        · rw [← e]; simp [hc']
        · rcases h.2.eq_or_lt with e' | e'
          · rw [e']; simp [hc']
          · exact absurd ⟨e, e'⟩ hk
      · exact (cpos k h).le
    by_cases c1 : a ≤ i ∧ i ≤ b
    · by_cases c2 : a ≤ i + 1 ∧ i + 1 ≤ b
      · exact Or.inl ⟨c1, c2⟩
      · right; left; refine ⟨?_, c1⟩
        have p2 := cpos _ c2
        have p1 := nn i fun h => c2 ⟨h.1.le.trans (Fin.le_def.2 (by omega)), Fin.le_def.2 (by have := Fin.lt_def.1 h.2; omega)⟩
        have : (p.1 - x i) * c (x (i + 1)) ≤ 0 := by nlinarith [mul_nonneg (sub_nonneg.2 h2) p1]
        have : p.1 - x i ≤ 0 := by by_contra q; push Not at q; linarith [mul_pos q p2]
        linarith
    · have p1 := cpos _ c1
      have c2 : a ≤ i + 1 ∧ i + 1 ≤ b := by
        by_contra c2
        have p2 := cpos _ c2
        have : 0 < (x (i + 1) - p.1) * c (x i) + (p.1 - x i) * c (x (i + 1)) := by
          rcases h1.eq_or_lt with e | e
          · rw [← e]; nlinarith [mul_pos (sub_pos.2 lt) p1]
          · nlinarith [mul_pos (sub_pos.2 e) p2, mul_nonneg (sub_nonneg.2 h2) p1.le]
        linarith
      right; right; refine ⟨?_, c2⟩
      have p2 := nn (i + 1) fun h => c1 ⟨Fin.le_def.2 (by have := Fin.lt_def.1 h.1; omega), Fin.le_def.2 (by have := Fin.lt_def.1 h.2; omega)⟩
      have : (x (i + 1) - p.1) * c (x i) ≤ 0 := by nlinarith [mul_nonneg (sub_nonneg.2 h1) p2]
      have : x (i + 1) - p.1 ≤ 0 := by by_contra q; push Not at q; linarith [mul_pos q p1]
      linarith
  -- the point is on the vertical line between the side and the chord
  have pa := pos a le_rfl ab.le
  have pb := pos b ab.le le_rfl
  have dn : 0 < x b - x a := by linarith
  have dm : 0 < x (i + 1) - x i := by linarith
  -- the point of the side and the point of the chord
  let s := (p.1 - x i) / (x (i + 1) - x i)
  let t := (p.1 - x a) / (x b - x a)
  let P : ℝ × ℝ := (1 - s) • vt x i + s • vt x (i + 1)
  let R : ℝ × ℝ := (1 - t) • vt x a + t • vt x b
  have hP : P = (p.1, (x i + x (i + 1)) * p.1 - x i * x (i + 1)) := by
    ext <;> simp only [P, s, vt, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp <;> ring
  have hR : R = (p.1, (x a + x b) * p.1 - x a * x b) := by
    ext <;> simp only [R, t, vt, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp <;> ring
  have s0 : 0 ≤ s := div_nonneg (by linarith) dm.le
  have s1 : s ≤ 1 := (div_le_one dm).2 (by linarith)
  have GP : 0 < G P := by
    show 0 < G ((1 - s) • vt x i + s • vt x (i + 1))
    rw [hG _ _ (by ring)]
    rcases both with ⟨c1, c2⟩ | ⟨e, c1⟩ | ⟨e, c2⟩
    · have q1 := pos _ c1.1 c1.2
      have q2 := pos _ c2.1 c2.2
      rcases s0.eq_or_lt with z | z
      · rw [← z]; linarith
      · nlinarith [mul_pos z q2, mul_nonneg (sub_nonneg.2 s1) q1.le]
    · have : s = 0 := by simp only [s]; rw [e, sub_self, zero_div]
      rw [this]; linarith [pos _ c1.1 c1.2]
    · have : s = 1 := by simp only [s]; rw [e, div_self dm.ne']
      rw [this]; linarith [pos _ c2.1 c2.2]
  have rng : x a ≤ p.1 ∧ p.1 ≤ x b := by
    have mono := hx.monotone
    rcases both with ⟨c1, c2⟩ | ⟨e, c1⟩ | ⟨e, c2⟩
    · exact ⟨(mono c1.1).trans h1, h2.trans (mono c2.2)⟩
    · rw [e]; exact ⟨mono c1.1, mono c1.2⟩
    · rw [e]; exact ⟨mono c2.1, mono c2.2⟩
  have t0 : 0 ≤ t := div_nonneg (by linarith) dn.le
  have t1 : t ≤ 1 := (div_le_one dn).2 (by linarith)
  have GR : 0 < G R := by
    show 0 < G ((1 - t) • vt x a + t • vt x b)
    rw [hG _ _ (by ring)]
    rcases t0.eq_or_lt with z | z
    · rw [← z]; linarith
    · nlinarith [mul_pos z pb, mul_nonneg (sub_nonneg.2 t1) pa.le]
  -- p between P and R
  have e1 : p.2 ≥ P.2 := by rw [hP]; show _ ≤ p.2; linarith
  have e2 : p.2 ≤ R.2 := by rw [hR]; show p.2 ≤ _; linarith
  rcases e1.eq_or_lt with z | z
  · rw [show p = P from Prod.ext (by rw [hP]) z.symm]; exact GP
  · have dz : 0 < R.2 - P.2 := by linarith
    have : p = (1 - (p.2 - P.2) / (R.2 - P.2)) • P + ((p.2 - P.2) / (R.2 - P.2)) • R := by
      refine Prod.ext ?_ ?_
      · have q1 : P.1 = p.1 := by rw [hP]
        have q2 : R.1 = p.1 := by rw [hR]
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; rw [q1, q2]; ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; field_simp; ring
    rw [this, hG _ _ (by ring)]
    have w0 : 0 < (p.2 - P.2) / (R.2 - P.2) := div_pos (by linarith) dz
    have w1 : (p.2 - P.2) / (R.2 - P.2) ≤ 1 := (div_le_one dz).2 (by linarith)
    nlinarith [mul_pos w0 GR, mul_nonneg (sub_nonneg.2 w1) GP.le]

/-- the polygon is in a box -/
theorem box : ∃ K : ℝ, ∀ p ∈ Pg x, |p.1| ≤ K ∧ |p.2| ≤ K := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ i, |x i| ≤ M := ⟨∑ i, |x i|, fun i => Finset.single_le_sum (f := fun i => |x i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)⟩
  refine ⟨M + 3 * M ^ 2, fun p hp => ?_⟩
  obtain ⟨i, i0, h1, h2⟩ := above hx hn hp
  have M0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have a1 := abs_le.1 (hM i)
  have a2 := abs_le.1 (hM (i + 1))
  have u : |p.1| ≤ M := abs_le.2 ⟨by linarith, by linarith⟩
  have pr : ∀ a b : ℝ, |a| ≤ M → |b| ≤ M → |a * b| ≤ M ^ 2 := fun a b ha hb => by rw [abs_mul, sq]; exact mul_le_mul ha hb (abs_nonneg _) M0
  have lo : 0 ≤ p.2 - (x i + x (i + 1)) * p.1 + x i * x (i + 1) := by
    have := hp i; unfold sd at this; rw [ite_eq_right i0] at this; linarith
  have up : p.2 - (x (lst n) + x 0) * p.1 + x (lst n) * x 0 ≤ 0 := by
    have := hp (lst n); unfold sd at this; rw [ite_eq_left (lst_succ hn), lst_succ hn] at this; linarith
  have b1 := abs_le.1 (pr _ _ (hM i) u)
  have b2 := abs_le.1 (pr _ _ (hM (i + 1)) u)
  have b3 := abs_le.1 (pr _ _ (hM i) (hM (i + 1)))
  have b4 := abs_le.1 (pr _ _ (hM (lst n)) u)
  have b5 := abs_le.1 (pr _ _ (hM 0) u)
  have b6 := abs_le.1 (pr _ _ (hM (lst n)) (hM 0))
  exact ⟨by nlinarith, abs_le.2 ⟨by nlinarith, by nlinarith⟩⟩

/-- at most two sides vanish at a point -/
theorem two_card {p : ℝ × ℝ} (hp : p ∈ Pg x) : (Finset.univ.filter fun i => sd x i p = 0).card ≤ 2 ∧ (2 ≤ (Finset.univ.filter fun i => sd x i p = 0).card → ∃ k, p = vt x k) := by
  have v : 2 ≤ (Finset.univ.filter fun i => sd x i p = 0).card → ∃ k, p = vt x k := fun h => by
    obtain ⟨i, hi, j, hj, ij⟩ := Finset.one_lt_card.1 h
    exact two_sides hx hn ij hp (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2
  refine ⟨?_, v⟩
  by_contra h
  push Not at h
  obtain ⟨k, rfl⟩ := v (by omega)
  have : (Finset.univ.filter fun i => sd x i (vt x k) = 0) ⊆ {k, k - 1} := fun i hi => by
    rcases (sd_vt_zero hx hn _ _).1 (Finset.mem_filter.1 hi).2 with q | q
    · simp [q]
    · simp [q]
  have := (Finset.card_le_card this).trans Finset.card_le_two
  omega

end

namespace Host

variable {r : ℕ} (H : Host r)

/-- (S0) and (S1) for the caps that do not depend on `s`; the neighbours are the ends of the edges of `A × B` -/
structure Sep : Prop where
  s0 : ∀ k k' x z, k ≠ k' → H.capn k (H.cell x z) < 0 → 0 < H.capn k' (H.cell x z)
  s1A : ∀ k k' i z, k ≠ k' → H.capn k (H.cell i z) < 0 → ¬ H.capn k' (H.cell (i + 1) z) < 0
  s1B : ∀ k k' x j, k ≠ k' → H.capn k (H.cell x j) < 0 → ¬ H.capn k' (H.cell x (j + 1)) < 0

/-- the sides as affine functions on the plane pair -/
noncomputable def sg : Fin H.nA ⊕ Fin H.nB → Pl →ᵃ[ℝ] ℝ
  | .inl i => let s : ℝ := if i + 1 = 0 then -1 else 1; af s (-(s * (H.xs i + H.xs (i + 1)))) 0 0 (s * (H.xs i * H.xs (i + 1)))
  | .inr j => let s : ℝ := if j + 1 = 0 then -1 else 1; af 0 0 s (-(s * (H.zs j + H.zs (j + 1)))) (s * (H.zs j * H.zs (j + 1)))

variable {H}

theorem sg_a (i : Fin H.nA) (p : Pl) : H.sg (.inl i) p = sd H.xs i p.1 := by
  show af _ _ _ _ _ p = _; rw [af_apply]; unfold sd; ring

theorem sg_b (j : Fin H.nB) (p : Pl) : H.sg (.inr j) p = sd H.zs j p.2 := by
  show af _ _ _ _ _ p = _; rw [af_apply]; unfold sd; ring

/-- the product `A × B` -/
def AB (H : Host r) : Set Pl := {p | ∀ i, 0 ≤ H.sg i p}

theorem AB_iff {p : Pl} : p ∈ H.AB ↔ p.1 ∈ Pg H.xs ∧ p.2 ∈ Pg H.zs := by
  constructor
  · exact fun h => ⟨fun i => by rw [← sg_a]; exact h _, fun i => by rw [← sg_b]; exact h _⟩
  · rintro ⟨h1, h2⟩ (i | i)
    · rw [sg_a]; exact h1 i
    · rw [sg_b]; exact h2 i

/-- a cell or a point inside an edge -/
def onE (H : Host r) (p : Pl) : Prop := (∃ x z, p = H.cell x z) ∨ (∃ i z, H.EA i z p) ∨ ∃ x j, H.EB x j p

theorem sides3 {p : Pl} (hp : p ∈ H.AB) (h : 3 ≤ (Finset.univ.filter fun i => H.sg i p = 0).card) : H.onE p := by
  obtain ⟨h1, h2⟩ := AB_iff.1 hp
  obtain ⟨c1, v1⟩ := two_card H.mono hA h1
  obtain ⟨c2, v2⟩ := two_card zs_mono hB h2
  have e : (Finset.univ.filter fun i => H.sg i p = 0).card = (Finset.univ.filter fun i => sd H.xs i p.1 = 0).card + (Finset.univ.filter fun i => sd H.zs i p.2 = 0).card := by
    rw [← Finset.card_disjSum]
    congr 1
    ext (i | i)
    · rw [Finset.inl_mem_disjSum, Finset.mem_filter, Finset.mem_filter, sg_a]; simp
    · rw [Finset.inr_mem_disjSum, Finset.mem_filter, Finset.mem_filter, sg_b]; simp
  rw [e] at h
  by_cases h' : 2 ≤ (Finset.univ.filter fun i => sd H.xs i p.1 = 0).card
  · obtain ⟨k, hk⟩ := v1 h'
    obtain ⟨j, hj⟩ := Finset.card_pos.1 (show 0 < (Finset.univ.filter fun i => sd H.zs i p.2 = 0).card by omega)
    obtain ⟨t, t0, t1, ht⟩ := on_side zs_mono hB h2 (Finset.mem_filter.1 hj).2
    rcases t0.eq_or_lt with rfl | t0
    · exact Or.inl ⟨k, j, Prod.ext hk (by rw [ht]; simp [cell])⟩
    · rcases t1.eq_or_lt with rfl | t1
      · exact Or.inl ⟨k, j + 1, Prod.ext hk (by rw [ht]; simp [cell])⟩
      · exact Or.inr (Or.inr ⟨k, j, t, t0, t1, Prod.ext hk ht⟩)
  · obtain ⟨k, hk⟩ := v2 (by omega)
    obtain ⟨j, hj⟩ := Finset.card_pos.1 (show 0 < (Finset.univ.filter fun i => sd H.xs i p.1 = 0).card by omega)
    obtain ⟨t, t0, t1, ht⟩ := on_side H.mono hA h1 (Finset.mem_filter.1 hj).2
    rcases t0.eq_or_lt with rfl | t0
    · exact Or.inl ⟨j, k, Prod.ext (by rw [ht]; simp [cell]) hk⟩
    · rcases t1.eq_or_lt with rfl | t1
      · exact Or.inl ⟨j + 1, k, Prod.ext (by rw [ht]; simp [cell]) hk⟩
      · exact Or.inr (Or.inl ⟨j, k, t, t0, t1, Prod.ext ht hk⟩)

theorem capA (g : Pl →ᵃ[ℝ] ℝ) {i z t p} (h : p = (((1 - t) • vt H.xs i + t • vt H.xs (i + 1), vt H.zs z) : Pl)) : g p = (1 - t) * g (H.cell i z) + t * g (H.cell (i + 1) z) := by
  have : p = (1 - t) • H.cell i z + t • H.cell (i + 1) z := by
    rw [h]; refine Prod.ext rfl ?_
    show vt H.zs z = (1 - t) • vt H.zs z + t • vt H.zs z
    module
  rw [this, Convex.combo_affine_apply (by ring)]; rfl

theorem capB (g : Pl →ᵃ[ℝ] ℝ) {x j t p} (h : p = ((vt H.xs x, (1 - t) • vt H.zs j + t • vt H.zs (j + 1)) : Pl)) : g p = (1 - t) * g (H.cell x j) + t * g (H.cell x (j + 1)) := by
  have : p = (1 - t) • H.cell x j + t • H.cell x (j + 1) := by
    rw [h]; refine Prod.ext ?_ rfl
    show vt H.xs x = (1 - t) • vt H.xs x + t • vt H.xs x
    module
  rw [this, Convex.combo_affine_apply (by ring)]; rfl

theorem one_neg {t a b : ℝ} (t0 : 0 < t) (t1 : t < 1) (h : (1 - t) * a + t * b < 0) : a < 0 ∨ b < 0 := by
  by_contra q; push Not at q; nlinarith [mul_nonneg (sub_nonneg.2 t1.le) q.1, mul_nonneg t0.le q.2]

/-- on an edge no two caps are negative at the ends -/
theorem Sep.edge (S : H.Sep) {p : Pl} (hp : H.onE p) {k k'} (kk : k ≠ k') (h : H.capn k p < 0) (h' : H.capn k' p < 0) : False := by
  rcases hp with ⟨x, z, rfl⟩ | ⟨i, z, t, t0, t1, e⟩ | ⟨x, j, t, t0, t1, e⟩
  · exact absurd (S.s0 _ _ _ _ kk h) (not_lt.2 h'.le)
  · rw [capA _ e] at h h'
    rcases one_neg t0 t1 h with a | a <;> rcases one_neg t0 t1 h' with b | b
    · exact absurd (S.s0 _ _ _ _ kk a) (not_lt.2 b.le)
    · exact S.s1A _ _ _ _ kk a b
    · exact S.s1A _ _ _ _ kk.symm b a
    · exact absurd (S.s0 _ _ _ _ kk a) (not_lt.2 b.le)
  · rw [capB _ e] at h h'
    rcases one_neg t0 t1 h with a | a <;> rcases one_neg t0 t1 h' with b | b
    · exact absurd (S.s0 _ _ _ _ kk a) (not_lt.2 b.le)
    · exact S.s1B _ _ _ _ kk a b
    · exact S.s1B _ _ _ _ kk.symm b a
    · exact absurd (S.s0 _ _ _ _ kk a) (not_lt.2 b.le)

theorem AB_compact : IsCompact H.AB := by
  obtain ⟨K, hK⟩ := box H.mono hA
  obtain ⟨K', hK'⟩ := box (zs_mono (H := H)) hB
  refine IsCompact.of_isClosed_subset (((isCompact_Icc (a := -K) (b := K)).prod (isCompact_Icc (a := -K) (b := K))).prod ((isCompact_Icc (a := -K') (b := K')).prod (isCompact_Icc (a := -K') (b := K')))) ?_ ?_
  · rw [show H.AB = ⋂ i, {p | 0 ≤ H.sg i p} by ext; simp [AB]]
    exact isClosed_iInter fun i => isClosed_le continuous_const (H.sg i).continuous_of_finiteDimensional
  · intro p hp
    obtain ⟨h1, h2⟩ := AB_iff.1 hp
    exact ⟨⟨abs_le.1 (hK _ h1).1, abs_le.1 (hK _ h1).2⟩, abs_le.1 (hK' _ h2).1, abs_le.1 (hK' _ h2).2⟩

/-- no point of `A × B` has two negative caps -/
theorem Sep.nod (S : H.Sep) {p : Pl} (hp : p ∈ H.AB) {k k'} (kk : k ≠ k') (h : H.capn k p < 0) (h' : H.capn k' p < 0) : False := by
  -- the part of `A × B` with `φ ≤ φ(p)`
  let g : Option (Fin H.nA ⊕ Fin H.nB) → Pl →ᵃ[ℝ] ℝ := fun i => i.elim (AffineMap.const ℝ Pl (H.capn k p) - H.capn k) H.sg
  let C : Set Pl := {q | ∀ i, 0 ≤ g i q}
  have gn : ∀ q, g none q = H.capn k p - H.capn k q := fun q => rfl
  have hC : ∀ q, q ∈ C → q ∈ H.AB ∧ H.capn k q < 0 := fun q hq => ⟨fun i => hq (some i), by have := hq none; rw [gn] at this; linarith⟩
  have cC : IsCompact C := AB_compact.of_isClosed_subset (by
    rw [show C = ⋂ i, {p | 0 ≤ g i p} by ext; simp [C]]
    exact isClosed_iInter fun i => isClosed_le continuous_const (g i).continuous_of_finiteDimensional) fun q hq => (hC q hq).1
  have pC : p ∈ C := fun i => by
    rcases i with _ | i
    · rw [gn, sub_self]
    · exact hp i
  let l : Pl →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (-(H.capn k').linear)
  have hl : ∀ a b, l a ≤ l b ↔ H.capn k' b ≤ H.capn k' a := fun a b => by
    have e := aff_add (H.capn k') a (b - a) 1
    rw [one_smul, add_sub_cancel, one_mul, map_sub] at e
    show -(H.capn k').linear a ≤ -(H.capn k').linear b ↔ _
    constructor <;> intro h <;> linarith
  obtain ⟨m, mC, hm⟩ := cC.exists_isMinOn ⟨p, pC⟩ (H.capn k').continuous_of_finiteDimensional.continuousOn
  have ex : IsExposed ℝ C {x ∈ C | ∀ y ∈ C, l y ≤ l x} := fun _ => ⟨l, rfl⟩
  obtain ⟨q, hq⟩ := (ex.isCompact cC).extremePoints_nonempty ⟨m, mC, fun y hy => (hl _ _).2 (hm hy)⟩
  have qC := ex.isExtreme.extremePoints_subset_extremePoints hq
  have qm := (mem_extremePoints_iff_left.1 hq).1
  have neg : H.capn k' q < 0 := lt_of_le_of_lt ((hl _ _).1 (qm.2 p pC)) h'
  obtain ⟨qAB, neg'⟩ := hC q qm.1
  refine S.edge (sides3 qAB ?_) kk neg' neg
  by_contra c
  push Not at c
  obtain ⟨d, d0, hd⟩ := dir g (insert none ((Finset.univ.filter fun i => H.sg i q = 0).map Function.Embedding.some)) (by
    refine lt_of_le_of_lt (Finset.card_insert_le _ _) ?_; rw [Finset.card_map]; omega)
  obtain ⟨i, i1, i2⟩ := ext_dir g qC d0
  refine i2 (hd i ?_)
  rcases i with _ | i
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (Finset.mem_map.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, i1⟩, rfl⟩)

/-- all functions of the polytope `Q'` -/
noncomputable def al (H : Host r) : (Fin H.nA ⊕ Fin H.nB) ⊕ H.Kn → Pl →ᵃ[ℝ] ℝ := Sum.elim H.sg H.capn

theorem Q'_eq : H.Q' = {p | ∀ i, 0 ≤ H.al i p} := by
  ext p; constructor
  · rintro ⟨h1, h2, h3⟩ ((i | i) | i)
    · show 0 ≤ H.sg (.inl i) p; rw [sg_a]; exact h1 i
    · show 0 ≤ H.sg (.inr i) p; rw [sg_b]; exact h2 i
    · exact h3 i
  · exact fun h => ⟨fun i => by rw [← sg_a]; exact h (.inl (.inl i)), fun i => by rw [← sg_b]; exact h (.inl (.inr i)), fun i => h (.inr i)⟩

/-- [MF, Step A.e]: the vertices are cells and points inside edges -/
theorem Sep.on (S : H.Sep) {q : Pl} (hq : q ∈ H.Ex') : H.onE q := by
  unfold Ex' at hq
  rw [Q'_eq] at hq
  have m := (mem_extremePoints_iff_left.1 hq).1
  have qAB : q ∈ H.AB := fun i => m (.inl i)
  refine sides3 qAB ?_
  by_contra c
  push Not at c
  set T := Finset.univ.filter fun i => H.sg i q = 0 with hT
  -- a cap that moves
  have ex : ∀ d : Pl, d ≠ 0 → (∀ i ∈ T, (H.sg i).linear d = 0) → ∃ k, H.capn k q = 0 ∧ (H.capn k).linear d ≠ 0 := fun d d0 hd => by
    obtain ⟨i | k, i1, i2⟩ := ext_dir H.al hq d0
    · exact absurd (hd i (Finset.mem_filter.2 ⟨Finset.mem_univ _, i1⟩)) i2
    · exact ⟨k, i1, i2⟩
  obtain ⟨e, e0, he⟩ := dir H.sg T (by omega)
  obtain ⟨k, k1, k2⟩ := ex e e0 he
  obtain ⟨d, d0, hd⟩ := dir H.al (insert (.inr k) (T.map Function.Embedding.inl)) (by
    refine lt_of_le_of_lt (Finset.card_insert_le _ _) ?_; rw [Finset.card_map]; omega)
  have hd1 : ∀ i ∈ T, (H.sg i).linear d = 0 := fun i hi => hd (.inl i) (Finset.mem_insert_of_mem (Finset.mem_map.2 ⟨i, hi, rfl⟩))
  have hd2 : (H.capn k).linear d = 0 := hd (.inr k) (Finset.mem_insert_self _ _)
  obtain ⟨k', k1', k2'⟩ := ex d d0 hd1
  have kk : k ≠ k' := fun h => k2' (h ▸ hd2)
  -- a direction in which both decrease
  set a := (H.capn k).linear e
  set a' := (H.capn k').linear d
  set c' := (H.capn k').linear e
  let D : Pl := (-a) • e + ((a * c' - 1) / a') • d
  have D1 : (H.capn k).linear D = -(a * a) := by
    simp only [D, map_add, map_smul, smul_eq_mul, hd2]; ring
  have D2 : (H.capn k').linear D = -1 := by
    simp only [D, map_add, map_smul, smul_eq_mul]
    show -a * c' + (a * c' - 1) / a' * a' = -1
    field_simp; ring
  have D3 : ∀ i ∈ T, (H.sg i).linear D = 0 := fun i hi => by
    simp only [D, map_add, map_smul, smul_eq_mul, he i hi, hd1 i hi]; ring
  obtain ⟨ε, h, e0⟩ := ((mv H.sg qAB D fun i hi => (D3 i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)).ge).and self_mem_nhdsWithin).exists
  have e0 : 0 < ε := e0
  refine S.nod (p := q + ε • D) h kk ?_ ?_
  · rw [aff_add, k1, D1]; have : 0 < a * a := mul_self_pos.2 k2; nlinarith
  · rw [aff_add, k1', D2]; linarith

theorem cell_ne (x z) {i : Fin H.nA} : H.cell i z - H.cell (i + 1) z ≠ 0 ∧ ∀ j, H.cell x j - H.cell x (j + 1) ≠ 0 := by
  constructor
  · intro h
    have := vt_inj H.mono (congrArg Prod.fst (sub_eq_zero.1 h))
    exact one_ne hA (add_eq_left.1 this.symm)
  · intro j h
    have := vt_inj zs_mono (congrArg Prod.snd (sub_eq_zero.1 h))
    exact one_ne hB (add_eq_left.1 this.symm)

theorem lin_sub (g : Pl →ᵃ[ℝ] ℝ) (p q : Pl) : g.linear (p - q) = g p - g q := by
  have := aff_add g q (p - q) 1
  rw [one_smul, add_sub_cancel, one_mul] at this; linarith

/-- a vertex inside an edge is the zero of a cap with one end in its hole -/
theorem ex_edge {q : Pl} (hq : q ∈ H.Ex') : (∀ i z, H.EA i z q → ∃ k, H.capn k q = 0 ∧ (H.capn k (H.cell i z) < 0 ∨ H.capn k (H.cell (i + 1) z) < 0)) ∧
    ∀ x j, H.EB x j q → ∃ k, H.capn k q = 0 ∧ (H.capn k (H.cell x j) < 0 ∨ H.capn k (H.cell x (j + 1)) < 0) := by
  unfold Ex' at hq
  rw [Q'_eq] at hq
  have nn : ∀ {t a b : ℝ}, 0 < t → t < 1 → (1 - t) * a + t * b = 0 → a - b ≠ 0 → a < 0 ∨ b < 0 := fun {t a b} t0 t1 h ne => by
    by_contra c; push Not at c
    have : a = 0 := by nlinarith [mul_nonneg (sub_nonneg.2 t1.le) c.1, mul_nonneg t0.le c.2, c.1]
    have : b = 0 := by nlinarith [mul_nonneg (sub_nonneg.2 t1.le) c.1, mul_nonneg t0.le c.2, c.2]
    exact ne (by linarith)
  have z0 : ∀ {t a b : ℝ}, 0 < t → t < 1 → (1 - t) * a + t * b = 0 → 0 ≤ a → 0 ≤ b → a - b = 0 := fun {t a b} t0 t1 h ha hb => by
    by_contra c
    rcases nn t0 t1 h c with q | q <;> linarith
  constructor
  · rintro i z ⟨t, t0, t1, e⟩
    obtain ⟨u | k, i1, i2⟩ := ext_dir H.al hq (cell_ne i z).1
    · refine absurd ?_ i2
      rw [lin_sub]
      have cl : ∀ x, 0 ≤ H.sg u (H.cell x z) := fun x => AB_iff.2 ⟨vt_mem H.mono hA x, vt_mem zs_mono hB z⟩ u
      exact z0 t0 t1 (by rw [← capA (H.al (.inl u)) e]; exact i1) (cl _) (cl _)
    · refine ⟨k, i1, nn t0 t1 (by rw [← capA (H.capn k) e]; exact i1) ?_⟩
      have := i2; rw [lin_sub] at this; exact this
  · rintro x j ⟨t, t0, t1, e⟩
    obtain ⟨u | k, i1, i2⟩ := ext_dir H.al hq ((cell_ne (H := H) (i := x) x j).2 j)
    · refine absurd ?_ i2
      rw [lin_sub]
      have cl : ∀ z, 0 ≤ H.sg u (H.cell x z) := fun z => AB_iff.2 ⟨vt_mem H.mono hA x, vt_mem zs_mono hB z⟩ u
      exact z0 t0 t1 (by rw [← capB (H.al (.inl u)) e]; exact i1) (cl _) (cl _)
    · refine ⟨k, i1, nn t0 t1 (by rw [← capB (H.capn k) e]; exact i1) ?_⟩
      have := i2; rw [lin_sub] at this; exact this

/-- the cap that is 0 there is the only one -/
theorem Sep.only (S : H.Sep) {k k'} : (∀ {i z q}, H.EA i z q → H.capn k q = 0 → (H.capn k (H.cell i z) < 0 ∨ H.capn k (H.cell (i + 1) z) < 0) → H.capn k' q = 0 → k = k') ∧
    ∀ {x j q}, H.EB x j q → H.capn k q = 0 → (H.capn k (H.cell x j) < 0 ∨ H.capn k (H.cell x (j + 1)) < 0) → H.capn k' q = 0 → k = k' := by
  constructor
  · rintro i z q ⟨t, t0, t1, e⟩ h hk h'
    by_contra kk
    rw [capA _ e] at h h'
    rcases hk with a | a
    · have b := S.s0 _ _ _ _ kk a
      exact S.s1A _ _ _ _ kk a (by by_contra c; push Not at c; nlinarith [mul_pos (sub_pos.2 t1) b, mul_nonneg t0.le c])
    · have b := S.s0 _ _ _ _ kk a
      exact S.s1A _ _ _ _ (Ne.symm kk) (by by_contra c; push Not at c; nlinarith [mul_pos t0 b, mul_nonneg (sub_nonneg.2 t1.le) c]) a
  · rintro x j q ⟨t, t0, t1, e⟩ h hk h'
    by_contra kk
    rw [capB _ e] at h h'
    rcases hk with a | a
    · have b := S.s0 _ _ _ _ kk a
      exact S.s1B _ _ _ _ kk a (by by_contra c; push Not at c; nlinarith [mul_pos (sub_pos.2 t1) b, mul_nonneg t0.le c])
    · have b := S.s0 _ _ _ _ kk a
      exact S.s1B _ _ _ _ (Ne.symm kk) (by by_contra c; push Not at c; nlinarith [mul_pos t0 b, mul_nonneg (sub_nonneg.2 t1.le) c]) a

theorem same_t {t t' a b : ℝ} (h : (1 - t) * a + t * b = 0) (h' : (1 - t') * a + t' * b = 0) (hn : a < 0 ∨ b < 0) : t = t' := by
  by_contra c
  have e : (t - t') * (b - a) = 0 := by linear_combination h - h'
  have := (mul_eq_zero.1 e).resolve_left (sub_ne_zero.2 c)
  obtain rfl : b = a := by linarith
  have : b = 0 := by linear_combination h
  rcases hn with q | q <;> linarith

/-- at most one vertex inside each edge -/
theorem Sep.one (S : H.Sep) {p p' : Pl} (hp : p ∈ H.Ex') (hp' : p' ∈ H.Ex') : (∀ i z, H.EA i z p → H.EA i z p' → p = p') ∧ ∀ x j, H.EB x j p → H.EB x j p' → p = p' := by
  constructor
  · intro i z h h'
    obtain ⟨k, k1, k2⟩ := (ex_edge hp).1 i z h
    obtain ⟨k', k1', k2'⟩ := (ex_edge hp').1 i z h'
    obtain ⟨t, t0, t1, e⟩ := h
    obtain ⟨t', t0', t1', e'⟩ := h'
    obtain rfl : k = k' := by
      by_contra kk
      rcases k2 with a | a <;> rcases k2' with b | b
      · exact absurd (S.s0 _ _ _ _ kk a) (not_lt.2 b.le)
      · exact S.s1A _ _ _ _ kk a b
      · exact S.s1A _ _ _ _ (Ne.symm kk) b a
      · exact absurd (S.s0 _ _ _ _ kk a) (not_lt.2 b.le)
    rw [capA _ e] at k1
    rw [capA _ e'] at k1'
    rw [e, e', same_t k1 k1' k2]
  · intro i z h h'
    obtain ⟨k, k1, k2⟩ := (ex_edge hp).2 i z h
    obtain ⟨k', k1', k2'⟩ := (ex_edge hp').2 i z h'
    obtain ⟨t, t0, t1, e⟩ := h
    obtain ⟨t', t0', t1', e'⟩ := h'
    obtain rfl : k = k' := by
      by_contra kk
      rcases k2 with a | a <;> rcases k2' with b | b
      · exact absurd (S.s0 _ _ _ _ kk a) (not_lt.2 b.le)
      · exact S.s1B _ _ _ _ kk a b
      · exact S.s1B _ _ _ _ (Ne.symm kk) b a
      · exact absurd (S.s0 _ _ _ _ kk a) (not_lt.2 b.le)
    rw [capB _ e] at k1
    rw [capB _ e'] at k1'
    rw [e, e', same_t k1 k1' k2]

/-- a cap that is `≤ 0` at no more than `c` cells is 0 at no more than `5c` vertices of `Q'` -/
theorem Sep.few (S : H.Sep) (k : H.Kn) {c : ℕ} (T : Finset (Fin H.nA × Fin H.nB)) (hT : ∀ x z, H.capn k (H.cell x z) ≤ 0 → (x, z) ∈ T) (hc : T.card ≤ c) :
    {p | p ∈ H.Ex' ∧ H.capn k p = 0}.Finite ∧ {p | p ∈ H.Ex' ∧ H.capn k p = 0}.ncard ≤ 5 * c := by
  have key := ncard_le (γ := T × Fin 5) {p | p ∈ H.Ex' ∧ H.capn k p = 0}
    (fun p s => match s with
      | (c, 0) => p = H.cell c.1.1 c.1.2
      | (c, 1) => H.EA c.1.1 c.1.2 p
      | (c, 2) => H.EA (c.1.1 - 1) c.1.2 p
      | (c, 3) => H.EB c.1.1 c.1.2 p
      | (c, 4) => H.EB c.1.1 (c.1.2 - 1) p) (fun p hp => by
      rcases S.on hp.1 with ⟨x, z, rfl⟩ | ⟨i, z, h⟩ | ⟨x, j, h⟩
      · exact ⟨(⟨(x, z), hT x z hp.2.le⟩, 0), rfl⟩
      · obtain ⟨k', k1, k2⟩ := (ex_edge hp.1).1 i z h
        obtain rfl := S.only.1 h k1 k2 hp.2
        rcases k2 with a | a
        · exact ⟨(⟨(i, z), hT _ _ a.le⟩, 1), h⟩
        · refine ⟨(⟨(i + 1, z), hT _ _ a.le⟩, 2), ?_⟩
          show H.EA (i + 1 - 1) z p
          rw [add_sub_cancel_right]; exact h
      · obtain ⟨k', k1, k2⟩ := (ex_edge hp.1).2 x j h
        obtain rfl := S.only.2 h k1 k2 hp.2
        rcases k2 with a | a
        · exact ⟨(⟨(x, j), hT _ _ a.le⟩, 3), h⟩
        · refine ⟨(⟨(x, j + 1), hT _ _ a.le⟩, 4), ?_⟩
          show H.EB x (j + 1 - 1) p
          rw [add_sub_cancel_right]; exact h) (fun p hp p' hp' s h h' => by
      obtain ⟨c, s⟩ := s
      fin_cases s
      · exact h.trans h'.symm
      · exact (S.one hp.1 hp'.1).1 _ _ h h'
      · exact (S.one hp.1 hp'.1).1 _ _ h h'
      · exact (S.one hp.1 hp'.1).2 _ _ h h'
      · exact (S.one hp.1 hp'.1).2 _ _ h h')
  refine ⟨key.1, key.2.trans ?_⟩
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]; omega

end Host

end PL.N2.Ex
