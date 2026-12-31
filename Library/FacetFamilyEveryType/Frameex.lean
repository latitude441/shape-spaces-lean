/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetFamilyEveryType.Half
public import Library.FacetFamilyEveryType.StepDefs
public import Library.FacetFamilyEveryType.Pins
public import Library.FacetEveryType.Frameex

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
`PT4.Fm.FrameExR`: each star has a linear frame in which it lies well in the rational window. `far`: far out all is good.

Notes on the statements. No cited theorem.

=== STATEMENTS
* far, frameExR : Each star has a linear frame of R^5 in which it lies well in the rational window (`frameExR`, the statement `FrameExR`).
-/

/-! # Facet family every type: frameex

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology

namespace PT4.Fm

open PT4.Fv PT4.Pa PT4.Pb PT4.Pc

open PT4.Pe

open PT4.Fk (dv dv_dot vd vd_apply)

theorem u_ne {O : Type} {m : ℕ} {K γ : ℝ} {u z : Fin m → ℝ} {q : Fin m → Option O} (P : Pn4 K γ u z q) (j : Fin m) : u j ≠ 0 := fun k => by
  have := abs_le.1 (P.uu j).2
  rw [k] at this; norm_num at this

/-- FAR OUT ALL IS GOOD -/
theorem far {I V : Type} [Finite I] [Finite V] {m : ℕ} {K γ : ℝ} {u z : Fin m → ℝ} {q : Fin m → Option (V ⊕ I)} (Pn : Pn4 K γ u z q) {w : V → Fin 4 → ℝ} {G : I → Fin 3 → ℝ}
    (good : Good4 u z q (Sum.elim w fun e => hat (G e))) {Q : I → E5} (Q0 : ∀ e, 0 < Q e 0) :
    ∀ᶠ M : ℝ in atTop, 0 < M ∧ Good4 u z q (cfg w (fun e => Q e + (M * Q e 0) • tauv) G) ∧
      (∀ e v, ¬ IsW v → 0 < (Q e + (M * Q e 0) • tauv) ⬝ᵥ x4 K u z q (cfg w (fun e => Q e + (M * Q e 0) • tauv) G) v) ∧
      ∀ e j, u j - (Q e + (M * Q e 0) • tauv) 1 / (Q e + (M * Q e 0) • tauv) 0 ≠ 0 := by
  have big : ∀ e, Tendsto (fun M : ℝ => Q e 0 + M * Q e 0) atTop atTop := fun e =>
    tendsto_atTop_add_const_left _ _ (tendsto_id.atTop_mul_const (Q0 e))
  have P0 : ∀ (M : ℝ) e, (Q e + (M * Q e 0) • tauv) 0 = Q e 0 + M * Q e 0 := fun M e => by
    rw [Pi.add_apply, Pi.smul_apply, tau0, smul_eq_mul, mul_one]
  have P1 : ∀ (M : ℝ) e, (Q e + (M * Q e 0) • tauv) 1 = Q e 1 := fun M e => by
    rw [Pi.add_apply, Pi.smul_apply, tau1, smul_zero, add_zero]
  have g3 : ∀ (M : ℝ) e, geo (Q e + (M * Q e 0) • tauv) (G e) = ![G e 0, G e 1, G e 2, -(Q e ⬝ᵥ Wv4 (hat (G e))) / (Q e 0 + M * Q e 0)] := fun M e => by
    have a : (Q e + (M * Q e 0) • tauv) ⬝ᵥ Wv4 (hat (G e)) = Q e ⬝ᵥ Wv4 (hat (G e)) := by
      rw [add_dotProduct, smul_dotProduct, tau_W]
      show _ + _ • (0 : ℝ) = _
      rw [smul_zero, add_zero]
    rw [← a, ← P0 M e, dotW]
    simp only [geo, hat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, add_zero]
  have lim : Tendsto (fun M : ℝ => cfg w (fun e => Q e + (M * Q e 0) • tauv) G) atTop (𝓝 (Sum.elim w fun e => hat (G e))) := by
    refine tendsto_pi_nhds.2 fun o => ?_
    rcases o with f | e
    · exact tendsto_const_nhds
    · show Tendsto (fun M : ℝ => geo (Q e + (M * Q e 0) • tauv) (G e)) atTop (𝓝 (hat (G e)))
      simp only [g3]
      refine tendsto_pi_nhds.2 fun i => ?_
      fin_cases i
      · exact tendsto_const_nhds
      · exact tendsto_const_nhds
      · exact tendsto_const_nhds
      · exact (tendsto_const_nhds (x := -(Q e ⬝ᵥ Wv4 (hat (G e))))).div_atTop (big e)
  refine (eventually_gt_atTop 0).and ((lim.eventually (good4_open good)).and (Eventually.and ?_ ?_))
  · refine eventually_all.2 fun e => ?_
    have m0 := Pn.m0
    have : NeZero (7 * m + 2) := ⟨by omega⟩
    refine eventually_all.2 fun v => ?_
    by_cases hv : IsW v
    · exact Eventually.of_forall fun M h => absurd hv h
    have lv := (continuous_apply v).continuousAt.tendsto.comp ((x4_c K u z q).continuousAt.tendsto.comp lim)
    have cd : ∀ r : E5, Continuous fun y : E5 => r ⬝ᵥ y := fun r => by simp only [dot5]; fun_prop
    have t1 := ((cd tauv).continuousAt.tendsto).comp lv
    have t2 := ((cd (Q e)).continuousAt.tendsto).comp lv
    have t3 := (Tendsto.atTop_mul_pos (tau_core Pn good v hv) (tendsto_id.atTop_mul_const (Q0 e)) t1).atTop_add t2
    refine (t3.eventually_gt_atTop 0).mono fun M hM _ => ?_
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul, add_comm]
    exact hM
  · refine eventually_all.2 fun e => eventually_all.2 fun j => ?_
    have t : Tendsto (fun M : ℝ => u j - Q e 1 / (Q e 0 + M * Q e 0)) atTop (𝓝 (u j - 0)) := tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop (big e))
    refine (t.eventually (isOpen_ne.mem_nhds (by rw [sub_zero]; exact u_ne Pn j))).mono fun M hM => ?_
    rw [P0, P1]; exact hM

theorem frameExR : FrameExR := by
  classical
  intro I _ h p St
  obtain ⟨V, _, inc, w, -, -, -, incI, two, ex, near⟩ := starVert I h p St
  obtain ⟨-, tab, gen⟩ := near.self_of_nhds
  obtain ⟨x, hx⟩ : ∃ x, x = w p := ⟨_, rfl⟩
  rw [← hx] at tab gen
  -- there are vertices, and at least two forms
  obtain ⟨yy, yy0, yy1, yy2⟩ := star_ne St
  have nV : Nonempty V := by
    obtain ⟨c, -, hc⟩ := gen yy yy1 yy2
    obtain ⟨f, -⟩ := gen_use (hc ▸ yy0)
    exact ⟨f⟩
  obtain ⟨f0⟩ := nV
  have two' : ∀ e : I, ∃ e', e' ≠ e := fun e => by
    obtain ⟨a, b, ab, -, -⟩ := two f0
    by_cases k : a = e
    · exact ⟨b, fun q => ab (k.trans q.symm)⟩
    · exact ⟨a, k⟩
  -- the form S
  obtain ⟨u, u1, u2⟩ := St.up
  have hu := u1.ne
  obtain ⟨S, hSdef⟩ : ∃ S : E5, S = ∑ e, p e - ((∑ e, p e) ⬝ᵥ u / (h ⬝ᵥ u)) • h := ⟨_, rfl⟩
  have Su : S ⬝ᵥ u = 0 := by rw [hSdef, sub_dotProduct, smul_dotProduct, smul_eq_mul, div_mul_cancel₀ _ hu, sub_self]
  have hS : ∀ y, h ⬝ᵥ y = 0 → S ⬝ᵥ y = ∑ e, p e ⬝ᵥ y := fun y k => by
    rw [hSdef, sub_dotProduct, smul_dotProduct, k, smul_zero, sub_zero, sum_dotProduct]
  have Sx : ∀ f, 0 < S ⬝ᵥ x f := fun f => by
    obtain ⟨a, b, c⟩ := tab f
    rw [hS _ b]
    refine lt_of_le_of_ne (Finset.sum_nonneg fun e _ => (c e).1) fun k => a (St.pt _ b fun e => ?_)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun e _ => (c e).1).1 k.symm e (Finset.mem_univ _)
  -- the points
  obtain ⟨g, hg⟩ := beyond St two' hS
  obtain ⟨y, hy⟩ : ∃ y : V ⊕ I → E5, y = Sum.elim (fun f => (S ⬝ᵥ x f)⁻¹ • x f) g := ⟨_, rfl⟩
  have yV : ∀ f, y (.inl f) = (S ⬝ᵥ x f)⁻¹ • x f := fun f => by rw [hy]; rfl
  have yI : ∀ e, y (.inr e) = g e := fun e => by rw [hy]; rfl
  have y1 : ∀ o, h ⬝ᵥ y o = 0 := by
    rintro (f | e)
    · rw [yV, dotProduct_smul, (tab f).2.1, smul_zero]
    · rw [yI]; exact (hg e).1
  have y2 : ∀ o, S ⬝ᵥ y o = 1 := by
    rintro (f | e)
    · rw [yV, dotProduct_smul, smul_eq_mul]; exact inv_mul_cancel₀ (Sx f).ne'
    · rw [yI]; exact (hg e).2.1
  have pV : ∀ e f, 0 ≤ p e ⬝ᵥ y (.inl f) ∧ (p e ⬝ᵥ y (.inl f) = 0 ↔ inc f e) := fun e f => by
    have i0 := inv_pos.2 (Sx f)
    rw [yV, dotProduct_smul, smul_eq_mul]
    exact ⟨mul_nonneg i0.le ((tab f).2.2 e).1, by rw [mul_eq_zero, or_iff_right i0.ne']; exact ((tab f).2.2 e).2⟩
  have gg : ∀ e e', e ≠ e' → 0 < p e ⬝ᵥ g e' := fun e e' k => by
    have a := (hg e').2.2.1; have b := (hg e').2.2.2 e k; linarith
  obtain ⟨f, J, fu, hJ, de⟩ := chart hu Su (y1 (.inl f0)) (y2 (.inl f0))
  -- the polytope
  have F : PU6.IsPolytope fun o => f (y o) := by
    refine poly hJ de ⟨.inl f0⟩ y1 y2 ?_ fun n hn v hv => ?_
    · rintro (a | e)
      · refine ⟨∑ e, if inc a e then p e else 0, ?_⟩
        have val : ∀ v : E5, (∑ e, if inc a e then p e else 0) ⬝ᵥ v = ∑ e, if inc a e then p e ⬝ᵥ v else 0 := fun v => by
          rw [sum_dotProduct]; exact Finset.sum_congr rfl fun e _ => by split_ifs; exacts [rfl, zero_dotProduct _]
        have z : (∑ e, if inc a e then p e ⬝ᵥ y (.inl a) else 0) = 0 := Finset.sum_eq_zero fun e _ => by
          split_ifs with k; exacts [(pV e a).2.2 k, rfl]
        intro o ho
        rw [val, val, z]
        rcases o with b | e
        · have : ∃ e, inc a e ∧ ¬ inc b e := by
            by_contra k; push Not at k
            exact ho (by rw [incI a b k])
          obtain ⟨e, e1, e2⟩ := this
          refine Finset.sum_pos' (fun i _ => ?_) ⟨e, Finset.mem_univ _, ?_⟩
          · split_ifs; exacts [(pV i b).1, le_rfl]
          · rw [ite_eq_left e1]; exact lt_of_le_of_ne (pV e b).1 fun q => e2 ((pV e b).2.1 q.symm)
        · rw [yI]
          obtain ⟨c, c1, c2⟩ : ∃ c, inc a c ∧ c ≠ e := by
            obtain ⟨c, d, cd, c1, d1⟩ := two a
            by_cases k : c = e
            · exact ⟨d, d1, fun q => cd (k.trans q.symm)⟩
            · exact ⟨c, c1, k⟩
          by_cases k : inc a e
          · have s1 := Finset.sum_erase_add (Finset.univ : Finset I) (fun i => if inc a i then p i ⬝ᵥ g e else 0) (Finset.mem_univ e)
            have s2 : (if inc a c then p c ⬝ᵥ g e else 0) ≤ ∑ i ∈ Finset.univ.erase e, if inc a i then p i ⬝ᵥ g e else 0 :=
              Finset.single_le_sum (f := fun i => if inc a i then p i ⬝ᵥ g e else 0) (fun i hi => by
                show 0 ≤ if inc a i then p i ⬝ᵥ g e else 0
                split_ifs; exacts [(gg i e (Finset.ne_of_mem_erase hi)).le, le_rfl]) (Finset.mem_erase.2 ⟨c2, Finset.mem_univ _⟩)
            rw [ite_eq_left c1] at s2
            simp only [ite_eq_left k] at s1
            have := (hg e).2.2.2 c c2
            linarith
          · refine Finset.sum_pos' (fun i _ => ?_) ⟨c, Finset.mem_univ _, ?_⟩
            · split_ifs with q; exacts [(gg i e fun r => k (r ▸ q)).le, le_rfl]
            · rw [ite_eq_left c1]; exact gg c e c2
      · refine ⟨p e, ?_⟩
        have a := (hg e).2.2.1
        rintro (b | e') k
        · rw [yI]; exact a.trans_le (pV e b).1
        · rw [yI, yI]; exact a.trans (gg e e' fun q => k (by rw [q]))
    · -- a form that is 0 at the vertices is 0 on ker h
      have nx : ∀ b, n ⬝ᵥ x b = 0 := fun b => by
        have := hn (.inl b)
        rw [yV, dotProduct_smul, smul_eq_mul, mul_eq_zero] at this
        exact this.resolve_left (inv_pos.2 (Sx b)).ne'
      have cone : ∀ v, h ⬝ᵥ v = 0 → (∀ e, 0 ≤ p e ⬝ᵥ v) → n ⬝ᵥ v = 0 := fun v a b => by
        obtain ⟨c, -, rfl⟩ := gen v a b
        rw [dotProduct_sum]
        exact Finset.sum_eq_zero fun b _ => by rw [dotProduct_smul, nx, smul_zero]
      choose r r1 r2 r3 using St.fac
      obtain ⟨c, hc⟩ : ∃ c, c = ∑ e, r e := ⟨_, rfl⟩
      have c1 : h ⬝ᵥ c = 0 := by rw [hc, dotProduct_sum]; exact Finset.sum_eq_zero fun e _ => r1 e
      have c2 : ∀ e, 0 < p e ⬝ᵥ c := fun e => by
        obtain ⟨e', k⟩ := two' e
        rw [hc, dotProduct_sum]
        refine Finset.sum_pos' (fun i _ => ?_) ⟨e', Finset.mem_univ _, r3 e' e k.symm⟩
        by_cases k : e = i
        · subst k; exact (r2 _).ge
        · exact (r3 i e k).le
      have ev : ∀ᶠ s : ℝ in 𝓝 0, ∀ e, 0 < p e ⬝ᵥ c + s * (p e ⬝ᵥ v) := eventually_all.2 fun e =>
        ((show Continuous fun s : ℝ => p e ⬝ᵥ c + s * (p e ⬝ᵥ v) by fun_prop).tendsto 0).eventually (lt_mem_nhds (by simpa using c2 e))
      obtain ⟨s, s1, s0⟩ := ((ev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin : ({0}ᶜ : Set ℝ) ∈ 𝓝[≠] (0 : ℝ))).exists
      have a1 := cone c c1 fun e => (c2 e).le
      have a2 := cone (c + s • v) (by rw [dotProduct_add, dotProduct_smul, c1, hv, smul_zero, add_zero]) fun e => by
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul]; exact (s1 e).le
      rw [dotProduct_add, dotProduct_smul, a1, zero_add, smul_eq_mul, mul_eq_zero] at a2
      exact a2.resolve_left s0
  -- the pins and the frame
  obtain ⟨m, l, K, γ, us, zs, q, l0, Pn, good, aK, au, az⟩ := pinsFourR (V ⊕ I) _ F
  obtain ⟨L1, L1h, L1u, L1y⟩ := frame1 hu Su fu de l0
  have Q0 : ∀ e, 0 < push L1 p e 0 := fun e => by
    have := push_dot L1 p e u
    rw [L1u, dotProduct_single, mul_one] at this
    rw [this]; exact u2 e
  let G : I → Fin 3 → ℝ := fun e => nb l (f (g e))
  let wV : V → Fin 4 → ℝ := fun a => hat (nb l (f (y (.inl a))))
  have eq : (fun o => ![l ^ 2 * f (y o) 0, l * f (y o) 1, l * f (y o) 2, 0]) = Sum.elim wV fun e => hat (G e) := by
    funext o; rcases o with a | e
    · rfl
    · show _ = hat (nb l (f (g e)))
      rw [← yI]; rfl
  rw [eq] at good
  obtain ⟨M, M0, good', core, slo⟩ := (far Pn good Q0).exists
  obtain ⟨L, hL, LL, Lp⟩ := frame2 L1 L1h M0
  have a0 : 0 < -(h ⬝ᵥ u) * (1 + M) := mul_pos (neg_pos.2 u1) (by positivity)
  have Lx : ∀ a, L (x a) = (S ⬝ᵥ x a) • Wv4 (wV a) := fun a => by
    rw [LL _ (tab a).2.1 hu, ← L1y _ (y1 (.inl a)) (y2 (.inl a)), yV, map_smul, smul_smul, mul_inv_cancel₀ (Sx a).ne', one_smul]
  have nr : (fun a => nor (L (x a))) = wV := funext fun a => by
    have s := (Sx a).ne'
    have W4 : Wv4 (wV a) 4 = 1 := rfl
    have W1 : Wv4 (wV a) 1 = wV a 0 := rfl
    have W2 : Wv4 (wV a) 2 = 1 + wV a 1 := rfl
    have W3 : Wv4 (wV a) 3 = wV a 2 := rfl
    rw [Lx]
    ext i
    fin_cases i
    · show (S ⬝ᵥ x a * Wv4 (wV a) 1) / (S ⬝ᵥ x a * Wv4 (wV a) 4) = wV a 0
      rw [W4, W1]; field_simp
    · show (S ⬝ᵥ x a * Wv4 (wV a) 2) / (S ⬝ᵥ x a * Wv4 (wV a) 4) - 1 = wV a 1
      rw [W4, W2]; field_simp; ring
    · show (S ⬝ᵥ x a * Wv4 (wV a) 3) / (S ⬝ᵥ x a * Wv4 (wV a) 4) = wV a 2
      rw [W4, W3]; field_simp
    · rfl
  have PG : ∀ e e', push L p e ⬝ᵥ Wv4 (hat (G e')) = p e ⬝ᵥ g e' := fun e e' => by
    have a := y1 (.inr e'); have b := y2 (.inr e')
    rw [yI] at a b
    rw [← L1y _ a b, ← LL _ a hu, push_dot]
  refine ⟨L, _, a0, hL, star_push St L a0 hL, V, inferInstance, fun a => L (x a), inc, m, K, γ, us, zs, q, G, ?_, fun a => ?_, Pn, ⟨aK, au, az⟩, fun e => ?_, ?_, fun e => ?_, fun e e' k => ?_, fun e e' k => ?_, ?_, ?_⟩
  · refine ⟨fun a k => (tab a).1 (L.map_eq_zero_iff.1 k), fun a => ?_, fun e a => ?_, fun Y Y1 Y2 => ?_, incI, two, ex⟩
    · have := hL (x a)
      rw [(tab a).2.1, eq_comm, neg_eq_zero, mul_eq_zero] at this
      exact this.resolve_left a0.ne'
    · rw [push_dot]; exact (tab a).2.2 e
    · obtain ⟨v, rfl⟩ : ∃ v, Y = L v := ⟨L.symm Y, (L.apply_symm_apply Y).symm⟩
      obtain ⟨c, c0, hc⟩ := gen v (by rw [hL, Y1, mul_zero, neg_zero]) fun e => by rw [← push_dot L]; exact Y2 e
      exact ⟨c, c0, by conv_lhs => rw [hc, map_sum]; simp only [map_smul]⟩
  · show 0 < L (x a) 4
    rw [Lx]; show 0 < S ⬝ᵥ x a * 1; rw [mul_one]; exact Sx a
  · rw [Lp]
    show 0 < push L1 p e 0 + M * push L1 p e 0 * 1
    have := Q0 e; positivity
  · rw [nr, Lp]; exact good'
  · rw [PG]; exact (hg e).2.2.1
  · rw [PG]; exact gg e e' k.symm
  · rw [PG, PG, PG, PG]
    have A := (hg e).2.2.1; have B := (hg e').2.2.1
    have C := (hg e).2.2.2 e' k; have D := (hg e').2.2.2 e k.symm
    nlinarith
  · rw [nr, Lp]; exact core
  · rw [Lp]; exact slo

end PT4.Fm
