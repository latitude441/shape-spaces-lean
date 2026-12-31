/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.NamelessSpaces.ShapeHost
public import Library.NamelessSpaces.Glueown

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # Nameless spaces: large host

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PL.N2.Ex

open PT4.Dm (EV Pol)

open PT4.Dim (FF Ix pp)

open PT4.Dm PT4.Dm.W

open PT4.Fdm PT4.Fdm.W PT4.Fdm.W.Big

open scoped Classical

section

variable {r : ℕ}

/-- the value at a point of `ℝ² × ℝ² × ℝ^r` -/
noncomputable def pv (q : Pt r) : Dual ℝ (FF r) := pnt q.1.1 q.1.2 q.2

theorem pv_ap (q : Pt r) (w : FF r) : pv q w = w.1 0 + q.1.1.1 * w.1 1 + q.1.1.2 * w.1 2 + q.1.2.1 * w.1 3 + q.1.2.2 * w.1 4 + ∑ j, q.2 j * w.2 j := pnt_all _ _ _ _

theorem pv_comb {ι : Type} [Fintype ι] (c : ι → ℝ) (q : ι → Pt r) (h : ∑ i, c i = 1) (w : FF r) : pv (∑ i, c i • q i) w = ∑ i, c i * pv (q i) w := by
  have e1 : ∀ g : Pt r →ₗ[ℝ] ℝ, g (∑ i, c i • q i) = ∑ i, c i * g (q i) := fun g => by rw [map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
  have a1 := e1 ((LinearMap.fst ℝ ℝ ℝ).comp ((LinearMap.fst ℝ _ _).comp (LinearMap.fst ℝ _ _)))
  have a2 := e1 ((LinearMap.snd ℝ ℝ ℝ).comp ((LinearMap.fst ℝ _ _).comp (LinearMap.fst ℝ _ _)))
  have a3 := e1 ((LinearMap.fst ℝ ℝ ℝ).comp ((LinearMap.snd ℝ _ _).comp (LinearMap.fst ℝ _ _)))
  have a4 := e1 ((LinearMap.snd ℝ ℝ ℝ).comp ((LinearMap.snd ℝ _ _).comp (LinearMap.fst ℝ _ _)))
  have a5 := fun j => e1 ((LinearMap.proj j).comp (LinearMap.snd ℝ Pl (Fin r → ℝ)))
  simp only [LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.proj_apply] at a1 a2 a3 a4 a5
  simp only [pv_ap, a1, a2, a3, a4, a5]
  simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin r)), show ∑ i, c i * w.1 0 = w.1 0 by rw [← Finset.sum_mul, h, one_mul]]

theorem pv_inj {q q' : Pt r} {c : ℝ} (h : pv q = c • pv q') : q = q' := by
  have H : ∀ w, pv q w = c * pv q' w := fun w => by rw [h]; rfl
  have c1 : c = 1 := by have := H (Pi.single 0 1, 0); simp only [pv_ap] at this; simpa using this.symm
  subst c1
  have h1 := H (Pi.single 1 1, 0); have h2 := H (Pi.single 2 1, 0); have h3 := H (Pi.single 3 1, 0); have h4 := H (Pi.single 4 1, 0)
  have h5 := fun j => H (0, Pi.single j 1)
  simp only [pv_ap] at h1 h2 h3 h4 h5
  refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)) (funext fun j => ?_)
  · simpa using h1
  · simpa using h2
  · simpa using h3
  · simpa using h4
  · have := h5 j; simpa [Pi.single_apply] using this

end

section

variable {r : ℕ} {S KU : Type} [Finite KU] (D : Shape r S KU) (O : D.Ok) (y : S) {N : ℕ} (hN : (srcSh D O y).L + 10 ≤ N)

theorem fn_pv (u : ((srcSh D O y).host N hN).U) (q : Pt r) : ((srcSh D O y).host N hN).fn u q = pv q (D.lst N N y (nmE D O y hN u)) := fn_lst D O y hN u q

theorem Q_conv {ι : Type} [Fintype ι] (c : ι → ℝ) (c0 : ∀ i, 0 ≤ c i) (q : ι → Pt r) (h : ∑ i, c i = 1) (hq : ∀ i, q i ∈ ((srcSh D O y).host N hN).Q) : ∑ i, c i • q i ∈ ((srcSh D O y).host N hN).Q := fun u => by
  rw [fn_pv, pv_comb c q h]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (c0 i) (by rw [← fn_pv]; exact hq i u)

/--
SOURCE. "the facets of R are the vertices of Q, and the facet of q contains the vertices of R that are 0 at q"; from [MF, Section A.7].
HAND PROOF. A facet form of the cone over the host, moved to the space of the functions on `ℝ^d`, is non-negative on all vectors of the list, so it is a positive multiple of the value at a point `q` (the normal form `nf`), and `q ∈ Q`. If `q` is inside a segment of `Q`, the values at the end points are 0
at all vectors that are 0 at `q`; a functional with this property is a multiple of the facet form, so the end points are `q`. Conversely, the value at a vertex `q` of `Q` is non-negative on the cone, so it is a sum of facet forms with factors `≥ 0`, and `q` is a convex combination of the points of the facets. As `q` is a vertex of `Q`, it is one of them.
FIDELITY. `x a`, `a ∈ ι`, are the vertex vectors of the host, `h φ` its facet forms (`Pol`), `Γ` the linear bijection of the construction, `e1` the names in the list of the shape. `N = N₁ = M₁`. -/
theorem facets_Q {m : ℕ} {ι Φ : Type} [Fintype ι] [Fintype Φ] (Γ : FF r ≃ₗ[ℝ] EV m) (e1 : ι ≃ Ix (D.n N) (PT4.Arith.mm N) (D.Cp N N) r KU) {x : ι → EV m} (hx : ∀ a, x a = Γ (D.lst N N y (e1 a))) {h : Φ → EV m} (P : Pol x h) :
    ∃ e : ι ≃ ((srcSh D O y).host N hN).U, (∀ a, nmE D O y hN (e a) = e1 a) ∧
      (∀ φ, ∃ q ∈ ((srcSh D O y).host N hN).Ex, ∀ a, h φ ⬝ᵥ x a = 0 ↔ ((srcSh D O y).host N hN).fn (e a) q = 0) ∧
      ∀ q ∈ ((srcSh D O y).host N hN).Ex, ∃ φ, ∀ a, h φ ⬝ᵥ x a = 0 ↔ ((srcSh D O y).host N hN).fn (e a) q = 0 := by
  let en := Equiv.ofBijective _ (nmE_bij D O y hN)
  let e : ι ≃ ((srcSh D O y).host N hN).U := e1.trans en.symm
  have he : ∀ a, nmE D O y hN (e a) = e1 a := fun a => en.apply_symm_apply (e1 a)
  have fx : ∀ a q, ((srcSh D O y).host N hN).fn (e a) q = pv q (D.lst N N y (e1 a)) := fun a q => by rw [fn_pv, he]
  have hL : D.L ≤ N := by have : D.L + 10 ≤ N := hN; omega
  have rep : ∀ ψ : Dual ℝ (FF r), ∃ t : EV m, ∀ w, t ⬝ᵥ Γ w = ψ w := fun ψ => by
    refine ⟨fun i => ψ (Γ.symm (Pi.single i 1)), fun w => ?_⟩
    have e4 : ∀ v : EV m, (fun i => ψ (Γ.symm (Pi.single i 1))) ⬝ᵥ v = ψ (Γ.symm v) := fun v => by
      conv_rhs => rw [← Finset.univ_sum_single v]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show (Pi.single i (v i) : EV m) = v i • Pi.single i 1 by rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, map_smul, smul_eq_mul, mul_comm]
    rw [e4, LinearEquiv.symm_apply_apply]
  -- the point of a facet
  have pt : ∀ φ, ∃ (c : ℝ) (q : Pt r), 0 < c ∧ (∀ w, h φ ⬝ᵥ Γ w = c * pv q w) ∧ q ∈ ((srcSh D O y).host N hN).Q := fun φ => by
    let ψ : Dual ℝ (FF r) := (dotProductBilin ℝ ℝ (h φ)).comp Γ.toLinearMap
    have ψv : ∀ w, ψ w = h φ ⬝ᵥ Γ w := fun w => rfl
    have ψx : ∀ i, ψ (D.lst N N y i) = h φ ⬝ᵥ x (e1.symm i) := fun i => by rw [ψv, hx, Equiv.apply_symm_apply]
    obtain ⟨c, p, q, τ, c0, e2, nn, -⟩ := O.points y hL hL (ψ := ψ) (fun k => by
      obtain ⟨i, hi⟩ := P.nz φ
      have := ψx (e1 i)
      rw [k, Equiv.symm_apply_apply] at this; rw [← this] at hi; exact lt_irrefl _ hi) fun i => by rw [ψx]; exact P.nn _ _
    exact ⟨c, ((p, q), τ), c0, fun w => by rw [← ψv, e2]; rfl, fun u => by rw [fn_pv]; exact nn _⟩
  choose c qq c0 hc hQ using pt
  have hz : ∀ φ a, h φ ⬝ᵥ x a = 0 ↔ ((srcSh D O y).host N hN).fn (e a) (qq φ) = 0 := fun φ a => by
    rw [hx, hc, fx, mul_eq_zero, or_iff_right (c0 φ).ne']
  refine ⟨e, he, fun φ => ⟨qq φ, ?_, hz φ⟩, fun q hq => ?_⟩
  · refine mem_extremePoints_iff_left.2 ⟨hQ φ, fun q1 h1 q2 h2 hs => ?_⟩
    obtain ⟨a, b, a0, b0, ab, e3⟩ := hs
    obtain ⟨t, ht⟩ := rep (pv q1)
    obtain ⟨c1, hc1⟩ := P.kf φ t fun i hi => by
      have z := (hz φ i).1 hi
      have co := pv_comb ![a, b] ![q1, q2] (by simp [ab]) (D.lst N N y (e1 i))
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at co
      rw [e3, ← fx, z] at co
      have n1 : 0 ≤ pv q1 (D.lst N N y (e1 i)) := by rw [← fx]; exact h1 _
      have n2 : 0 ≤ pv q2 (D.lst N N y (e1 i)) := by rw [← fx]; exact h2 _
      rw [hx, ht]
      nlinarith [mul_nonneg a0.le n1, mul_nonneg b0.le n2]
    refine pv_inj (c := c1 * c φ) (LinearMap.ext fun w => ?_)
    rw [← ht, hc1, smul_dotProduct, hc, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]
  · obtain ⟨t, ht⟩ := rep (pv q)
    obtain ⟨d, d0, hd⟩ := P.dc.cf t fun i => by rw [hx, ht, ← fx]; exact hq.1 _
    have pq : ∀ w, pv q w = ∑ φ, (d φ * c φ) * pv (qq φ) w := fun w => by
      rw [← ht, hd, sum_dotProduct]; exact Finset.sum_congr rfl fun φ _ => by rw [smul_dotProduct, hc, smul_eq_mul, mul_assoc]
    have s1 : ∑ φ, d φ * c φ = 1 := by
      have := pq (Pi.single 0 1, 0); simp only [pv_ap] at this; simpa using this.symm
    have qe : q = ∑ φ, (d φ * c φ) • qq φ := pv_inj (c := 1) (LinearMap.ext fun w => by rw [one_smul, pv_comb _ _ s1, pq])
    have mem : q ∈ convexHull ℝ (Set.range qq) := by
      rw [qe]; exact (convex_convexHull ℝ _).sum_mem (fun φ _ => mul_nonneg (d0 φ) (c0 φ).le) s1 fun φ _ => subset_convexHull ℝ _ ⟨φ, rfl⟩
    have sub : convexHull ℝ (Set.range qq) ⊆ ((srcSh D O y).host N hN).Q := by
      refine convexHull_min (by rintro _ ⟨φ, rfl⟩; exact hQ φ) fun q1 h1 q2 h2 a b a0 b0 ab => ?_
      have := Q_conv D O y hN ![a, b] (by intro i; fin_cases i; exacts [a0, b0]) ![q1, q2] (by simp [ab]) (by intro i; fin_cases i; exacts [h1, h2])
      simpa [Fin.sum_univ_two] using this
    obtain ⟨φ, rfl⟩ := extremePoints_convexHull_subset (inter_extremePoints_subset_extremePoints_of_subset sub ⟨mem, hq⟩)
    exact ⟨φ, hz φ⟩

end

section

open PT4.Fp (Reg)

open PU6 (IsPolytope IsCombIso)

open PT4Fin (IsFacet)

variable {r n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V] {S : Set (Fin n → ℝ)} [MulAction G S]

variable {X : S → V → Fin (r + 3 + 1) → ℝ} {V0 : Set V} {ρ : G →* Matrix.orthogonalGroup (Fin (r + 3 + 1)) ℝ} {D : CutData G X V0} {ω N : ℕ}

/-- the action as a homomorphism -/
def sgH (C : Carrier ρ X V0) (H : HostSys ρ D ω N) : G →* Equiv.Perm (Nm H) where
  toFun := sg C H
  map_one' := Equiv.ext fun i => by rcases i with a | ⟨h, q⟩ <;> simp [sg]
  map_mul' g g' := Equiv.ext fun i => by rcases i with a | ⟨h, q⟩ <;> simp [sg, mul_smul, mul_assoc]

/--
SOURCE.
HAND PROOF. The facets of `P_y` are the facets `q_k = 0` of the hosts, the `M_p`, and the facets of `X_y` without a vertex in `V₀`. A facet of the last kind contains no vertex of a host. If `M_p` contains a vertex `a` of the host at `gv₀`, then `p ∈ I_{gv₀}` and `p` is 0 there, and by the action `a` lies on a form of `I_{v₀}`; So a facet with a side or a cube form of a large host is a facet `q_k = 0` of this host. By the correspondence of the facets of the host and the vertices of `Q` (`P1`, `P2`) this is the facet of a vertex `q` of `Q`. Conversely the facet of the host at a vertex `q` at which a side or a cube form is 0 is not `-h` or one of the `p`, so it is a facet of `P_y`.
FIDELITY. `e`: the names of the vertices of the host at the base vertex `o₀` in the notation of the section. `oth`: the other facets are the facets of the other hosts, the `M_p` and the facets of `X_y` outside `V₀`; `b` is a bound for their number. -/
theorem large_of (C : Carrier ρ X V0) (hn : ∀ (g : G) (y : S), nsq (g • y).1 = nsq y.1) {H : HostSys ρ D ω N} (P : Glued H) (y0 : S) (o0 : H.O) (Hs : Host r) (e : (H.host o0).U ≃ Hs.U)
    (P1 : ∀ f, ∃ q ∈ Hs.Ex, ∀ a, (H.host o0).inc f a ↔ Hs.fn (e a) q = 0) (P2 : ∀ q ∈ Hs.Ex, ∃ f, ∀ a, (H.host o0).inc f a ↔ Hs.fn (e a) q = 0)
    (P3 : ∀ i a, (H.host o0).inc (.inl i) a → ¬ (Hs.sideU (e a) ∨ Hs.cubeU (e a))) (b : ℕ)
    (bd : {F : Set (Nm H) | (∃ g o k, o ≠ o0 ∧ F = FQ H g o k) ∨ (∃ u ∈ V0, ∃ p ∈ IN D u, F = FM H p y0) ∨ ∃ Z, Fc X Z ∧ Z ∩ V0 = ∅ ∧ F = {i | ∃ a, i = .inl a ∧ a.1 ∈ Z}}.ncard ≤ b) :
    ∃ L : Large Hs G (Nm H) (P.P y0) b, ∀ g, L.act g = sg C H g := by
  let lg : G × Hs.U → Nm H := fun x => .inr (x.1, ⟨o0, e.symm x.2⟩)
  have lgi : Function.Injective lg := by
    rintro ⟨g, u⟩ ⟨g', u'⟩ h
    have h := Sum.inr.inj h
    have h1 := congrArg Prod.fst h
    have h2 := eq_of_heq (Sigma.mk.inj (congrArg Prod.snd h)).2
    exact Prod.ext h1 (e.symm.injective h2)
  have FQe : ∀ g k q, (∀ a, (H.host o0).inc (.inr k) a ↔ Hs.fn (e a) q = 0) → FQ H g o0 k = (fun u => lg (g, u)) '' Hs.zer q := fun g k q hq => by
    ext i; constructor
    · rintro ⟨a, rfl, ha⟩
      exact ⟨e a, (hq a).1 ha, by show (.inr (g, ⟨o0, e.symm (e a)⟩) : Nm H) = _; rw [Equiv.symm_apply_apply]⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨e.symm u, rfl, (hq _).2 (by rw [Equiv.apply_symm_apply]; exact hu)⟩
  refine ⟨{ poly := P.poly y0, lg := lg, inj := lgi, act := sgH C H, act_lg := fun g h u => rfl, act_aut := fun g => sg_comb C P hn g y0, own := fun F hF g u hu hm => ?_, isf := fun g q hq hu => ?_, oth := ?_ }, fun g => rfl⟩
  · rcases (P.facets y0 F).1 hF with ⟨g', o, k, rfl⟩ | ⟨v, hv, p, hp, rfl⟩ | ⟨Z, -, -, rfl⟩
    · obtain ⟨a, ha, hi⟩ := hm
      have ha := Sum.inr.inj ha
      obtain rfl : g = g' := congrArg Prod.fst ha
      obtain rfl : o0 = o := congrArg Sigma.fst (congrArg Prod.snd ha)
      obtain ⟨q, hq, hz⟩ := P1 (.inr k)
      exact ⟨q, hq, FQe g k q hz⟩
    · obtain ⟨h1, h2⟩ : p ∈ IN D (g • H.base o0) ∧ fm ρ D p y0 (vec H y0 (lg (g, u))) = 0 := hm
      obtain ⟨p', hp'⟩ := fm_base C hn H g o0 p h1
      have h2 : fm ρ D p y0 (ac (ρ g).1 ((H.host o0).R (g⁻¹ • y0) (e.symm u))) = 0 := h2
      rw [hp'] at h2
      have := P3 (some p') _ (((H.host o0).table (g⁻¹ • y0) (.inl (some p')) (e.symm u)).1 h2)
      rw [Equiv.apply_symm_apply] at this; exact absurd hu this
    · obtain ⟨a, ha, -⟩ := hm; cases ha
  · obtain ⟨u, hs, hz⟩ := hu
    obtain ⟨f, hf⟩ := P2 q hq
    rcases f with i | k
    · have := P3 i (e.symm u) ((hf _).2 (by rw [Equiv.apply_symm_apply]; exact hz))
      rw [Equiv.apply_symm_apply] at this; exact absurd hs this
    · rw [← FQe g k q hf]; exact (P.facets y0 _).2 (Or.inl ⟨g, o0, k, rfl⟩)
  · refine (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans bd
    rintro F ⟨hF, hno⟩
    rcases (P.facets y0 F).1 hF with ⟨g', o, k, rfl⟩ | h | h
    · by_cases q : o = o0
      · subst q
        obtain ⟨q, hq, hz⟩ := P1 (.inr k)
        exact absurd ⟨g', q, hq, FQe g' k q hz⟩ hno
      · exact Or.inl ⟨g', o, k, q, rfl⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

end

end PL.N2.Ex
