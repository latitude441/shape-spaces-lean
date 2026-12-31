/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwoFacesMeeting.Lists
public import Library.DisjointFacesFree.EdgeLemmas

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Edges in a face, and the cut of a polytope at a face, every dimension.
WORDS. `Pol x l` is the double description of a polytope cone, Z its table. `On Z T` = the vertices on all facets of T. `Ed Z u v`: [u, v] is an edge (no third vertex is on all facets that contain u and v).
`edge_in`: induction on the face. If [v, w] is no edge, a third vertex u is on all facets with v and w. Take the greatest s with l_f(x_w - s x_u) >= 0 for all facets f at v; one of them, not through u, is 0 there. If phi(x_w - s x_u) > 0, then a vertex i with phi > 0 is on this facet and in the face; go on in the smaller face. If not, exchange w and u; both fail only if x_w is a combination of x_u and x_v. `conn_in`: let u be >= 0, 0 at w only. If v is not w, `edge_in` for phi = u(v) z - z(v) u gives an edge to a vertex with a smaller quotient u/z and z > 0.
`cut_pol`: a vector z with h(z) >= 0 is a combination of the vertices off N and of points of h = 0 on segments [q, w] (`Lst.cut`); by `edge_in` for the sum of the forms of T there is an edge from q to a vertex off t on all facets with q and w.

Notes on the statements. No cited theorem.

=== STATEMENTS
* cut_pol : Edges in a face, and the cut of a polytope at a face, every dimension.
* sumT : The sum of the forms of T
* out_edge : From a vertex q of N an edge leaves t in each face with q that is not inside t
* cut_pol' : The same for each way to count the new names
-/

/-! # Two faces meeting: cutface

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix

set_option linter.unusedSectionVars false

namespace PT4.Fac

open PT4.Dm PT4.Jq

open PT4.Jl (ext3 tight Pol.sw)

export PT4.NocE (On)

export PT4.NocE (Ed)

section

variable {n : ℕ} {W Φ : Type} [Fintype W] [Fintype Φ] {x : W → EV n} {l : Φ → EV n} {Z : Φ → W → Prop}

export PT4.NocE (gtP)

export PT4.NocE (sepV)

export PT4.NocE (lift_v)

export PT4.NocE (low)

export PT4.NocE (edge_in)

export PT4.NocE (edge_span)

export PT4.NocE (StepIn)

export PT4.NocE (conn_in)

/-! ## The cut at a face -/
/-- the new vertices: those off N, and one on each edge from N to a vertex off t -/
abbrev EW (Z : Φ → W → Prop) (N O : W → Prop) : Type := {w // ¬ N w} ⊕ {p : W × W // N p.1 ∧ (¬ N p.2 ∧ ¬ O p.2) ∧ Ed Z p.1 p.2}

def ex (x : W → EV n) (Z : Φ → W → Prop) (h : EV n) (N O : W → Prop) : EW Z N O → EV n := Sum.elim (fun w => x w.1) fun p => cp x h p.1.1 p.1.2

def eZ (Z : Φ → W → Prop) (N O : W → Prop) : Option Φ → EW Z N O → Prop
  | some f, .inl w => Z f w.1
  | some f, .inr p => Z f p.1.1 ∧ Z f p.1.2
  | none, .inl w => O w.1
  | none, .inr _ => True

/-- the conditions of a cut at the face t = On Z T -/
structure CutAt (x : W → EV n) (Z : Φ → W → Prop) (T : Set Φ) (h : EV n) (N O : W → Prop) : Prop where
  sg : Sgn x h N O
  tt : ∀ w, On Z T w ↔ N w ∨ O w
  ne : ∃ q, N q
  nf : ∀ f, ∃ w, Z f w ∧ ¬ On Z T w

variable {T : Set Φ} {h : EV n} {N O : W → Prop}

theorem cp_dot (u : EV n) (q w : W) : u ⬝ᵥ cp x h q w = (h ⬝ᵥ x w) * (u ⬝ᵥ x q) + -(h ⬝ᵥ x q) * (u ⬝ᵥ x w) := by
  rw [cp, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring

/-- the sum of the forms of T -/
theorem sumT (P : Pol x l) (tb : ∀ f w, l f ⬝ᵥ x w = 0 ↔ Z f w) (T : Set Φ) : ∃ a : EV n, ∀ w, 0 ≤ a ⬝ᵥ x w ∧ (a ⬝ᵥ x w = 0 ↔ On Z T w) := by
  classical
  refine ⟨∑ f, if f ∈ T then l f else 0, fun w => ?_⟩
  have e : (∑ f, if f ∈ T then l f else 0) ⬝ᵥ x w = ∑ f, if f ∈ T then l f ⬝ᵥ x w else 0 := by
    rw [sum_dotProduct]; exact Finset.sum_congr rfl fun f _ => by split_ifs; exacts [rfl, zero_dotProduct _]
  have t : ∀ f ∈ Finset.univ, 0 ≤ if f ∈ T then l f ⬝ᵥ x w else 0 := fun f _ => by split_ifs; exacts [P.nn _ _, le_rfl]
  rw [e]
  refine ⟨Finset.sum_nonneg t, (Finset.sum_eq_zero_iff_of_nonneg t).trans ⟨fun k f hf => ?_, fun k f _ => ?_⟩⟩
  · have := k f (Finset.mem_univ f); rw [ite_eq_left hf] at this; exact (tb _ _).1 this
  · split_ifs with q; exacts [(tb _ _).2 (k f q), rfl]

/-- from a vertex q of N an edge leaves t in each face with q that is not inside t -/
theorem out_edge (P : Pol x l) (tb : ∀ f w, l f ⬝ᵥ x w = 0 ↔ Z f w) (C : CutAt x Z T h N O) {q w : W} (hq : N q) (hw : ¬ On Z T w) (T' : Set Φ) (q1 : On Z T' q) (w1 : On Z T' w) : ∃ w', On Z T' w' ∧ N q ∧ (¬ N w' ∧ ¬ O w') ∧ Ed Z q w' := by
  obtain ⟨a, ha⟩ := sumT P tb T
  obtain ⟨w', a1, a2, a3⟩ := edge_in P tb (φ := a) ((ha q).2.2 ((C.tt q).2 (.inl hq))) _ T' le_rfl q1 w w1 (lt_of_le_of_ne (ha w).1 fun k => hw ((ha w).2.1 k.symm))
  have : ¬ On Z T w' := fun k => a3.ne' ((ha w').2.2 k)
  rw [C.tt, not_or] at this
  exact ⟨w', a1, hq, this, a2⟩

theorem e_tab (P : Pol x l) (tb : ∀ f w, l f ⬝ᵥ x w = 0 ↔ Z f w) (S : Sgn x h N O) : ∀ f w, 0 ≤ cm l h f ⬝ᵥ ex x Z h N O w ∧ (cm l h f ⬝ᵥ ex x Z h N O w = 0 ↔ eZ Z N O f w) := by
  have p1 : ∀ p : {p : W × W // N p.1 ∧ (¬ N p.2 ∧ ¬ O p.2) ∧ Ed Z p.1 p.2}, 0 < h ⬝ᵥ x p.1.2 ∧ 0 < -(h ⬝ᵥ x p.1.1) := fun p => ⟨S.gt p.2.2.1.1 p.2.2.1.2, by have := (S.neg _).2 p.2.1; linarith⟩
  rintro (_ | f) (w | p)
  · exact ⟨not_lt.1 fun q => w.2 ((S.neg _).1 q), S.zer _⟩
  · have : h ⬝ᵥ cp x h p.1.1 p.1.2 = 0 := by rw [cp_dot]; ring
    exact ⟨this.ge, iff_of_true this trivial⟩
  · exact ⟨P.nn _ _, tb _ _⟩
  · have a := mul_nonneg (p1 p).1.le (P.nn f p.1.1)
    have b := mul_nonneg (p1 p).2.le (P.nn f p.1.2)
    show 0 ≤ l f ⬝ᵥ cp x h p.1.1 p.1.2 ∧ (l f ⬝ᵥ cp x h p.1.1 p.1.2 = 0 ↔ _)
    rw [cp_dot]
    refine ⟨add_nonneg a b, ⟨fun q => ⟨(tb _ _).1 ?_, (tb _ _).1 ?_⟩, fun q => by rw [(tb _ _).2 q.1, (tb _ _).2 q.2]; ring⟩⟩
    · exact (mul_eq_zero.1 (le_antisymm (by linarith) a)).resolve_left (p1 p).1.ne'
    · exact (mul_eq_zero.1 (le_antisymm (by linarith) b)).resolve_left (p1 p).2.ne'

open Classical in
theorem cut_pol (P : Pol x l) (tb : ∀ f w, l f ⬝ᵥ x w = 0 ↔ Z f w) (C : CutAt x Z T h N O) : Pol (ex x Z h N O) (cm l h) := by
  have S := C.sg
  have tab := e_tab (Z := Z) P tb S
  have L := lst_of P tb
  obtain ⟨q0, hq0⟩ := C.ne
  obtain ⟨g0, -⟩ : ∃ g : Φ, True := by
    by_contra k; push Not at k
    exact L.x0 q0 (L.pt _ fun f => (k f).elim)
  obtain ⟨w0, -, hw0⟩ := C.nf g0
  have hw0' : ¬ N w0 ∧ ¬ O w0 := by rwa [C.tt, not_or] at hw0
  have hp := S.gt hw0'.1 hw0'.2
  have hn := (S.neg _).2 hq0
  have L' := L.cut S ⟨w0, hw0'⟩
  -- the vectors generate
  have co : ∀ z, (∀ f, 0 ≤ cm l h f ⬝ᵥ z) → InC (ex x Z h N O) z := by
    refine gen L'.pt (fun w f => (tab f w).1) fun z z0 hz => ?_
    obtain ⟨c, c0, hc⟩ := L'.co z hz
    obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by by_contra k; push Not at k; exact z0 (by rw [hc]; exact Finset.sum_eq_zero fun i _ => by rw [k i, zero_smul])
    have ti : ∀ f, cm l h f ⬝ᵥ z = 0 → cZ Z N O f i := fun f hf => by
      rw [hc, dotProduct_sum] at hf
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by rw [dotProduct_smul, smul_eq_mul]; exact mul_nonneg (c0 i) (L'.nn f i)).1 hf i (Finset.mem_univ i)
      rw [dotProduct_smul, smul_eq_mul] at this
      exact (L'.tb f i).1 ((mul_eq_zero.1 this).resolve_left hi)
    have fin : ∀ k : EW Z N O, (∀ f, cm l h f ⬝ᵥ z = 0 → eZ Z N O f k) → ∃ k, (∀ f, cm l h f ⬝ᵥ z = 0 → cm l h f ⬝ᵥ ex x Z h N O k = 0) ∧ ∃ f, 0 < cm l h f ⬝ᵥ ex x Z h N O k := fun k hk => by
      refine ⟨k, fun f hf => (tab f k).2.2 (hk f hf), ?_⟩
      by_contra q; push Not at q
      have k0 : ex x Z h N O k = 0 := L'.pt _ fun f => le_antisymm (q f) (tab f k).1
      obtain ⟨u, hu⟩ := P.pos
      have : 0 < u ⬝ᵥ ex x Z h N O k := by
        rcases k with w | p
        · exact hu _
        · show 0 < u ⬝ᵥ cp x h p.1.1 p.1.2
          rw [cp_dot]
          exact add_pos (mul_pos (S.gt p.2.2.1.1 p.2.2.1.2) (hu _)) (mul_pos (by have := (S.neg _).2 p.2.1; linarith) (hu _))
      rw [k0, dotProduct_zero] at this; exact lt_irrefl _ this
    rcases i with w | p
    · exact fin (.inl w) fun f hf => by have := ti f hf; rcases f with _ | f <;> exact this
    · obtain ⟨w', a1, a2⟩ := out_edge P tb C (q := p.1.1) (w := p.2.1) p.1.2 (by rw [C.tt, not_or]; exact p.2.2) {f | Z f p.1.1 ∧ Z f p.2.1} (fun f hf => hf.1) fun f hf => hf.2
      exact fin (.inr ⟨(p.1.1, w'), a2⟩) fun f hf => by
        have := ti f hf
        rcases f with _ | f
        · trivial
        · exact ⟨this.1, a1 f this⟩
  -- an inner point on h = 0
  obtain ⟨p, p0, p1⟩ : ∃ p, h ⬝ᵥ p = 0 ∧ ∀ f, 0 < l f ⬝ᵥ p := by
    obtain ⟨p, hp'⟩ := PT4.Dd.inner_vec P
    have ev : ∀ (u : EV n) (s : ℝ) (w : W), u ⬝ᵥ (p + s • x w) = u ⬝ᵥ p + s * (u ⬝ᵥ x w) := fun u s w => by rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    rcases le_total 0 (h ⬝ᵥ p) with k | k
    · refine ⟨p + ((h ⬝ᵥ p) / -(h ⬝ᵥ x q0)) • x q0, ?_, fun f => ?_⟩
      · rw [ev]; field_simp [hn.ne]; ring
      · rw [ev]; exact add_pos_of_pos_of_nonneg (hp' f) (mul_nonneg (div_nonneg k (by linarith)) (P.nn _ _))
    · refine ⟨p + (-(h ⬝ᵥ p) / (h ⬝ᵥ x w0)) • x w0, ?_, fun f => ?_⟩
      · rw [ev]; field_simp [hp.ne']; ring
      · rw [ev]; exact add_pos_of_pos_of_nonneg (hp' f) (mul_nonneg (div_nonneg (by linarith) hp.le) (P.nn _ _))
  have some0 : ∀ (f : Option Φ) z, (∀ g, 0 ≤ cm l h g ⬝ᵥ z) → 0 < cm l h f ⬝ᵥ z → ∃ i, 0 < cm l h f ⬝ᵥ ex x Z h N O i := fun f z hz h0 => by
    by_contra k; push Not at k
    obtain ⟨c, c0, hc⟩ := co z hz
    rw [hc, dotProduct_sum] at h0
    refine absurd h0 (not_lt.2 (Finset.sum_nonpos fun i _ => ?_))
    rw [dotProduct_smul, smul_eq_mul]; exact mul_nonpos_of_nonneg_of_nonpos (c0 i) (k i)
  refine ⟨fun f w => (tab f w).1, ?_, ?_, ?_, ?_, ?_, ?_, co⟩
  · obtain ⟨u, hu⟩ := P.pos
    refine ⟨u, ?_⟩
    rintro (w | p)
    · exact hu _
    · show 0 < u ⬝ᵥ cp x h p.1.1 p.1.2
      rw [cp_dot]; exact add_pos (mul_pos (S.gt p.2.2.1.1 p.2.2.1.2) (hu _)) (mul_pos (by have := (S.neg _).2 p.2.1; linarith) (hu _))
  · rintro (_ | f)
    · exact ⟨.inl ⟨w0, hw0'.1⟩, hp⟩
    · exact some0 (some f) p (by rintro (_ | g); exacts [p0.ge, (p1 g).le]) (p1 f)
  · rintro (v | r) z hz
    · exact P.kv v.1 z fun f hf => hz (some f) hf
    · obtain ⟨⟨q, w⟩, hq, hw, e⟩ := r
      obtain ⟨a, b, rfl⟩ := edge_span P tb e (z := z) fun f a b => hz (some f) ((tab (some f) _).2.2 ⟨a, b⟩)
      have h0 := hz none ((tab none _).2.2 trivial)
      change h ⬝ᵥ (a • x q + b • x w) = 0 at h0
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h0
      have hw' : 0 < h ⬝ᵥ x w := S.gt hw.1 hw.2
      refine ⟨a / (h ⬝ᵥ x w), ?_⟩
      show _ = _ • cp x h q w
      have : b = -(a / (h ⬝ᵥ x w) * (h ⬝ᵥ x q)) := by field_simp; linarith
      rw [cp, this, smul_sub, smul_smul, smul_smul, div_mul_cancel₀ _ hw'.ne', sub_eq_add_neg, neg_smul]
  · rintro (_ | f) ψ hψ
    · -- h
      have z0 : ∀ z, h ⬝ᵥ z = 0 → (∀ f, 0 ≤ l f ⬝ᵥ z) → ψ ⬝ᵥ z = 0 := fun z h0 h1 => by
        obtain ⟨c, c0, hc⟩ := co z (by rintro (_ | g); exacts [h0.ge, h1 g])
        rw [hc, dotProduct_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases k : c i = 0
        · rw [k, zero_smul, dotProduct_zero]
        · rw [dotProduct_smul, hψ i, smul_zero]
          have h0 : cm l h none ⬝ᵥ z = 0 := h0
          rw [hc, dotProduct_sum] at h0
          have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by rw [dotProduct_smul, smul_eq_mul]; exact mul_nonneg (c0 i) (tab none i).1).1 h0 i (Finset.mem_univ i)
          rw [dotProduct_smul, smul_eq_mul] at this
          exact (mul_eq_zero.1 this).resolve_left k
      have z1 : ∀ z, h ⬝ᵥ z = 0 → ψ ⬝ᵥ z = 0 := fun z h0 => by
        obtain ⟨N, hN⟩ := (Set.finite_range fun f => -(l f ⬝ᵥ z) / (l f ⬝ᵥ p)).bddAbove
        have := z0 (z + N • p) (by rw [dotProduct_add, h0, dotProduct_smul, p0, smul_zero, add_zero]) fun f => by
          have := hN ⟨f, rfl⟩
          simp only [div_le_iff₀ (p1 f)] at this
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul]; linarith
        rwa [dotProduct_add, dotProduct_smul, z0 p p0 fun f => (p1 f).le, smul_zero, add_zero] at this
      refine ⟨(ψ ⬝ᵥ x w0) / (h ⬝ᵥ x w0), dotProduct_eq _ _ fun z => ?_⟩
      have := z1 (z - ((h ⬝ᵥ z) / (h ⬝ᵥ x w0)) • x w0) (by rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hp.ne', sub_self])
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_eq_zero] at this
      show _ = _ • h ⬝ᵥ z
      rw [this, smul_dotProduct, smul_eq_mul]; ring
    · refine P.kf f ψ fun v hv => ?_
      by_cases k : N v
      · obtain ⟨w, w1, w2⟩ := C.nf f
        obtain ⟨w', a1, a2⟩ := out_edge P tb C k w2 {f} (by rintro _ rfl; exact (tb _ _).1 hv) (by rintro _ rfl; exact w1)
        have fw := a1 f rfl
        have b1 : ψ ⬝ᵥ cp x h v w' = 0 := hψ (.inr ⟨(v, w'), a2⟩) ((tab (some f) (.inr ⟨(v, w'), a2⟩)).2.2 ⟨(tb _ _).1 hv, fw⟩)
        have b2 : ψ ⬝ᵥ x w' = 0 := hψ (.inl ⟨w', a2.2.1.1⟩) ((tb _ _).2 fw)
        rw [cp_dot, b2, mul_zero, add_zero] at b1
        exact (mul_eq_zero.1 b1).resolve_left (S.gt a2.2.1.1 a2.2.1.2).ne'
      · exact hψ (.inl ⟨v, k⟩) hv
  · have zz : ∀ {i j : EW Z N O} {c : ℝ}, ex x Z h N O j = c • ex x Z h N O i → ∀ f, eZ Z N O f i → eZ Z N O f j := fun {i j c} e f hf => (tab f j).2.1 (by rw [e, dotProduct_smul, (tab f i).2.2 hf, smul_zero])
    have xs : ∀ {i j : EW Z N O} {c : ℝ}, ex x Z h N O j = c • ex x Z h N O i → ex x Z h N O i = c⁻¹ • ex x Z h N O j := fun {i j c} e => by
      have : c ≠ 0 := fun q => by
        rw [q, zero_smul] at e
        obtain ⟨u, hu⟩ := P.pos
        have : 0 < u ⬝ᵥ ex x Z h N O j := by
          rcases j with w | p
          · exact hu _
          · show 0 < u ⬝ᵥ cp x h p.1.1 p.1.2
            rw [cp_dot]; exact add_pos (mul_pos (S.gt p.2.2.1.1 p.2.2.1.2) (hu _)) (mul_pos (by have := (S.neg _).2 p.2.1; linarith) (hu _))
        rw [e, dotProduct_zero] at this; exact lt_irrefl _ this
      rw [e, smul_smul, inv_mul_cancel₀ this, one_smul]
    have mix : ∀ (v : {w // ¬ N w}) (r : {p : W × W // N p.1 ∧ (¬ N p.2 ∧ ¬ O p.2) ∧ Ed Z p.1 p.2}) (c : ℝ), ex x Z h N O (.inr r) = c • ex x Z h N O (.inl v) → False := fun v r c e => by
      have : r.1.1 = v.1 := by
        by_contra k
        obtain ⟨f, f1, f2⟩ := sepV P tb k
        exact f2 (zz e (some f) f1).1
      exact v.2 (this ▸ r.2.1)
    rintro (v | r) (v' | r') c e
    · have := P.iv v.1 v'.1 c e
      exact congrArg _ (Subtype.ext this)
    · exact (mix v r' c e).elim
    · exact (mix v' r _ (xs e)).elim
    · have a : ∀ f, Z f r.1.1 → Z f r.1.2 → Z f r'.1.1 ∧ Z f r'.1.2 := fun f a b => zz e (some f) ⟨a, b⟩
      have e1 : r'.1.1 = r.1.1 := (r.2.2.2.2 _ fun f b c => (a f b c).1).resolve_right fun q => r.2.2.1.1 (q ▸ r'.2.1)
      have e2 : r'.1.2 = r.1.2 := (r.2.2.2.2 _ fun f b c => (a f b c).2).resolve_left fun q => r'.2.2.1.1 (by rw [q]; exact r.2.1)
      exact congrArg _ (Subtype.ext (Prod.ext e1 e2))
  · have no : ∀ f c, h = c • l f → False := fun f c e => by
      have a := P.nn f w0; have b := P.nn f q0
      have e1 : ∀ v, h ⬝ᵥ x v = c * (l f ⬝ᵥ x v) := fun v => by rw [e, smul_dotProduct, smul_eq_mul]
      rw [e1] at hp hn
      have : 0 < c := by by_contra k; push Not at k; nlinarith
      nlinarith
    rintro (_ | f) (_ | g) c e
    · rfl
    · exfalso
      have e : l g = c • h := e
      have c0 : c ≠ 0 := fun q => by obtain ⟨w, hw⟩ := P.nz g; rw [e, q, zero_smul, zero_dotProduct] at hw; exact lt_irrefl _ hw
      exact no g c⁻¹ (by rw [e, smul_smul, inv_mul_cancel₀ c0, one_smul])
    · exact (no f c e).elim
    · exact congrArg some (P.jf f g c e)

/-- the same for each way to count the new names -/
theorem cut_pol' (P : Pol x l) (tb : ∀ f w, l f ⬝ᵥ x w = 0 ↔ Z f w) (C : CutAt x Z T h N O) [i1 : Fintype (EW Z N O)] : Pol (ex x Z h N O) (cm l h) := by
  convert cut_pol P tb C

end

end PT4.Fac
