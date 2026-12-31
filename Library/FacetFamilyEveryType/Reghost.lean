/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetFamilyEveryType.Regcore
public import Library.FacetFamilyEveryType.Regdef

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The hosts with regular vertices for a family in the window frame.
`host_servedR`: `host_servedF` with `PT4.Fr.FServedR` in the place of `PT4.Fa.FServed`: each vertex of the host is regular over Q as a function of the point y of S (with the factor 1 in the window frame). `gl_R`: a family served in this sense stays so under a linear change with regular entries.
A vertex of the host is a vector of the core or a vector W of the window. The core has regular columns and caps (`family_hostR`); the caps of the window and the vectors W are regular (`cap_reg`, `wv_reg`); the change of the window is rational. So `gv_R` gives regular vectors. (gl_R) If kap(y) x(y) is regular, then so is kap(y) M(y)^(-1) x(y), since M^(-1) = adj M / det M.

Notes on the statements. No cited theorem.

=== STATEMENTS
* gl_R, host_servedR : The theorem with `FServedR` in the place of `FServed`: the vertices of the hosts are regular functions of the point of S (`host_servedR`). To be served in this sense does not change under a linear change with regular entries (`gl_R`).
* th_R : The change of the window is regular
-/

/-! # Facet family every type: reghost

An extract: this file holds only a part of the declarations of a larger file. -/

open PT4.Red hiding val aff

open Module Matrix PT4.Arith PT4.Per PT4.Ari

open PT4.Cls (VV gv gvec Inc1 PG sv sv_pt T_A T_B T_C)

open PT4.Fp (Reg)

namespace PT4.Fm

open PT4.Fv (E5 Pol)

open PT4.Pa

open PT4.Fk (dv dv_dot vd vd_apply)

open PT4.Fr (FServedR)

open PT4.Fa (RQ rq_rat reg_rq Reg.one Reg.zero gl_core Reg.iv)

open PT4.Fb hiding Dc ofs cx cl Ex Dp_T Dm_T cl_in cl_cases cl_le ofs_mono vp

open PT4.Pb hiding Pn4

/-- a family with regular vertices stays one under a regular linear change and positive factors -/
theorem gl_R {s : Type} {E H : Finset (MvPolynomial s ℚ)} {N : ℕ} {I : Type} [Fintype I] {h h' : Basic E H → E5} {p p' : Basic E H → I → E5} (D : FServedR E H N h' p')
    {M : Basic E H → Matrix (Fin 5) (Fin 5) ℝ} (Md : ∀ y, (M y).det ≠ 0) (Mr : ∀ i j, Reg E H fun y => M y i j) (a : Basic E H → ℝ) (b : Basic E H → I → ℝ) (a0 : ∀ j, 0 < a j) (b0 : ∀ j e, 0 < b j e)
    (hh : ∀ j y, h j ⬝ᵥ y = a j * (h' j ⬝ᵥ (M j *ᵥ y))) (hp : ∀ j e y, p j e ⬝ᵥ y = b j e * (p' j e ⬝ᵥ (M j *ᵥ y))) : FServedR E H N h p := by
  obtain ⟨U, S, _, _, x, f, Z, hN, h1, h2, h3, h4, hL, h5⟩ := D
  obtain ⟨f', g1, g2, g3⟩ := gl_core h1 h2 h3 (fun j => eqm (Md j)) a b a0 b0 hh hp
  refine ⟨U, S, inferInstance, inferInstance, _, f', Z, hN, g1, g2, g3, h4, fun u => ?_, fun w t ht => ?_⟩
  · obtain ⟨κ, k0, hk⟩ := hL u
    refine ⟨κ, k0, fun i => ?_⟩
    have : (fun y => κ y * (eqm (Md y)).symm (x y u) i) = fun y => ∑ l, iv (M y) i l * (κ y * x y u l) := funext fun y => by
      show κ y * ∑ l, iv (M y) i l * x y u l = _
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    rw [this]
    exact Reg.sum _ fun l => (Reg.iv Mr Md i l).mul (hk l)
  · obtain ⟨y, Ψ, c, hc, hy⟩ := h5 w t ht
    exact ⟨y, (eqm (Md y)).trans Ψ, c, fun u => ⟨(hc u).1, by rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]; exact (hc u).2⟩, hy⟩

/-- the change of the window is regular -/
theorem th_R {s : Type} {E H : Finset (MvPolynomial s ℚ)} {α d δ : ℝ} (α0 : 0 < α) (r : IsRat α ∧ IsRat d ∧ IsRat δ) {v : Basic E H → E5} (hv : ∀ a, Reg E H fun y => v y a) (a : Fin 5) : Reg E H fun y => th d δ α0 (v y) a := by
  have q := isRat_iff.1 r.1
  have n2 : (2 : ℝ) ∈ RQ := ofNat_mem RQ 2
  have hd := isRat_iff.1 r.2.1
  have hδ := isRat_iff.1 r.2.2
  have a2 : ∀ _ : Basic E H, α ^ 2 ≠ 0 := fun _ => (pow_pos α0 2).ne'
  have e1 : Reg E H fun y => v y 1 / α - 2 * d * v y 2 / α ^ 2 := ((hv 1).div (reg_rq q) fun _ => α0.ne').sub (((reg_rq (mul_mem n2 hd)).mul (hv 2)).div (reg_rq (pow_mem q 2)) a2)
  have e2 : Reg E H fun y => v y 2 / α ^ 2 := (hv 2).div (reg_rq (pow_mem q 2)) a2
  have e3 : Reg E H fun y => v y 3 - 2 * δ * v y 4 := (hv 3).sub ((reg_rq (mul_mem n2 hδ)).mul (hv 4))
  show Reg E H fun y => thf α d δ (v y) a
  fin_cases a
  · exact ((((hv 0).sub (e1.mul (reg_rq hd))).sub (e2.mul (reg_rq (pow_mem hd 2)))).sub (e3.mul (reg_rq hδ))).sub ((hv 4).mul (reg_rq (pow_mem hδ 2)))
  · exact e1
  · exact e2
  · exact e3
  · exact hv 4

theorem host_servedR {σ : Type} [Fintype σ] {E Hs : Finset (MvPolynomial σ ℚ)} (hne0 : (Basic E Hs).Nonempty) (N : ℕ) {I V : Type} [Fintype I] [Fintype V] {m : ℕ} [NeZero (7 * m + 2)] {K γ : ℝ} {u z : Fin m → ℝ} {q : Fin m → Option (V ⊕ I)} (Pn : Pn4 K γ u z q) (hK : IsRat K) (hu : ∀ j, IsRat (u j)) (hz : ∀ j, IsRat (z j))
    (w : Basic E Hs → V → Fin 4 → ℝ) (P : Basic E Hs → I → E5) (G : Basic E Hs → I → Fin 3 → ℝ) (inc : V → I → Prop)
    (alg : ∀ o i, Reg E Hs fun j => cfg (w j) (P j) (G j) o i) (good : ∀ j, Good4 u z q (cfg (w j) (P j) (G j)))
    (lat : ∀ s s', ∀ φ : Dual ℝ E5, (∀ v, 0 ≤ φ (x4 K u z q (cfg (w s) (P s) (G s)) v)) → ∃ φ' : Dual ℝ E5, (∀ v, 0 ≤ φ' (x4 K u z q (cfg (w s') (P s') (G s')) v)) ∧ ∀ v, φ' (x4 K u z q (cfg (w s') (P s') (G s')) v) = 0 ↔ φ (x4 K u z q (cfg (w s) (P s) (G s)) v) = 0)
    (w3 : ∀ j f, w j f 3 = 0) (star : ∀ j, Star (-tauv) (P j)) (pos : ∀ j e, 0 < P j e 0)
    (core0 : ∀ j v, ¬ IsW v → 0 < tauv ⬝ᵥ x4 K u z q (cfg (w j) (P j) (G j)) v) (coreP : ∀ j e v, ¬ IsW v → 0 < P j e ⬝ᵥ x4 K u z q (cfg (w j) (P j) (G j)) v)
    (gn : ∀ j e e', e' ≠ e → 0 < P j e ⬝ᵥ Wv4 (geo (P j e') (G j e'))) (g3 : ∀ j e, 0 < geo (P j e) (G j e) 3)
    (tab : ∀ j e f, 0 ≤ P j e ⬝ᵥ Wv4 (w j f) ∧ (P j e ⬝ᵥ Wv4 (w j f) = 0 ↔ inc f e))
    (gen : ∀ j y, tauv ⬝ᵥ y = 0 → (∀ e, 0 ≤ P j e ⬝ᵥ y) → ∃ c : V → ℝ, (∀ f, 0 ≤ c f) ∧ y = ∑ f, c f • Wv4 (w j f))
    (incI : ∀ f f', (∀ e, inc f e → inc f' e) → f = f') (two : ∀ f, ∃ e e', e ≠ e' ∧ inc f e ∧ inc f e') (ex : ∀ e, ∃ f, inc f e) (hne : Nonempty I) : FServedR E Hs N (fun _ => -tauv) P := by
  classical
  obtain ⟨g, hg⟩ : ∃ g : Basic E Hs → V ⊕ I → Fin 4 → ℝ, g = fun j => cfg (w j) (P j) (G j) := ⟨_, rfl⟩
  have hgj : ∀ j, cfg (w j) (P j) (G j) = g j := fun j => by rw [hg]
  simp only [hgj] at alg good lat core0 coreP
  have gV : ∀ j f, g j (.inl f) = w j f := fun j f => by rw [hg]; rfl
  have gI : ∀ j e, g j (.inr e) = geo (P j e) (G j e) := fun j e => by rw [hg]; rfl
  -- the window
  have c1 : ((-5 : ℚ) : ℝ) = -5 := by norm_num
  have c2 : ((5 : ℚ) : ℝ) = 5 := by norm_num
  have W0 := win4 Pn g good lat
  let X : Basic E Hs → Fin (7 * m) → ℝ := fun j => cx K u (a4 u z q (g j)) (b4 u z q (g j))
  have W1 : Win (7 * m + 2) 17 (fun s => Fb.bx ((-5 : ℚ) : ℝ) ((5 : ℚ) : ℝ) (X s)) (fun r => -8 + (r : ℝ)) (fun s => Dc K u (a4 u z q (g s)) (b4 u z q (g s))) (fun s o => Wc4 (g s o)) (fun _ j => pt (u j)) (fun s j => (z j, Z4 u z q (g s) j)) (fun j k => k.1 = j) (fun j o => q j = some o) (fun j t => t = 7 * j + 2 ∨ t = 7 * j + 3) := by
    rw [c1, c2]; exact W0
  have hreg : ∀ t, Reg E Hs fun y => X y t := col_reg Pn hK hu hz alg good
  obtain ⟨S', g2, Λ, ι, _, _, N1, M1, t0, r0, pl, ξ, C, α, d, δ, bij, α0, rat3, fld, regc, hN, er, H⟩ := family_hostR E Hs hne0 (-5) 5 (fun y => X y) hreg (fun y => (Pn.ex (good _)).mono) (fun y j => by
    have := abs_le.1 ((Pn.ex (good y)).rng j)
    rw [c1, c2]; constructor <;> linarith [this.1, this.2]) (-8) ⟨-8, by norm_num⟩ W1 N
  obtain ⟨gi, gi1, gi2⟩ := Function.bijective_iff_has_inverse.1 bij
  let nm : S' → Basic E Hs := fun s => g2 s
  let cs : Basic E Hs → S' := fun j => gi j
  have nc : ∀ j, nm (cs j) = j := fun j => by exact gi2 j
  have cn : ∀ s, cs (nm s) = s := fun s => by exact gi1 s
  let _ : Fintype (VV (ι ⊕ (Fin m × Bool)) N1 M1 (Fintype.card Λ)) := Fintype.ofFinite _
  let y0 : S' := cs ⟨hne0.choose, hne0.choose_spec⟩
  let _ : Fintype (Cl N1 M1 ξ C (fun v k => Etr α d δ (Dc K u (a4 u z q (g (g2 v))) (b4 u z q (g (g2 v))) k)) y0) := Fintype.ofFinite _
  have A := H.conf y0
  let U := VV (ι ⊕ (Fin m × Bool)) N1 M1 (Fintype.card Λ) ⊕ (V ⊕ I)
  let θ : E5 ≃ₗ[ℝ] E5 := th d δ α0
  let B : S' → VV (ι ⊕ (Fin m × Bool)) N1 M1 (Fintype.card Λ) → E5 := fun s => gv N1 M1 (Fintype.card Λ) (XF (ξ s)) (Sum.elim (C s) fun k => Etr α d δ (Dc K u (a4 u z q (g (g2 s))) (b4 u z q (g (g2 s))) k))
  let xs : S' → U → E5 := fun s => Sum.elim (B s) fun o => (Etr α d δ (Wc4 (g (g2 s) o))).vec
  have xW : ∀ s o, xs s (.inr o) = θ (Wv4 (g (nm s) o)) := fun s o => by
    show (Etr α d δ (Wc4 (g (g2 s) o))).vec = _
    rw [Etr_vec d δ α0, Wv4_eq ((good _).g1 o)]
  let fr : E5 → E5 := fun n => dv ((vd n).comp θ.symm.toLinearMap)
  have fre : ∀ n y, fr n ⬝ᵥ y = n ⬝ᵥ θ.symm y := fun n y => dv_dot _ _
  have frW : ∀ n s o, fr n ⬝ᵥ xs s (.inr o) = n ⬝ᵥ Wv4 (g (nm s) o) := fun n s o => by rw [fre, xW, LinearEquiv.symm_apply_apply]
  -- a point inside of the window is > 0 on the core of the host
  have posB : ∀ s (n : E5), 0 < n 0 → (∀ v, ¬ IsW v → 0 < n ⬝ᵥ x4 K u z q (g (nm s)) v) → ∀ v, 0 < fr n ⬝ᵥ xs s (.inl v) := by
    intro s n n0 hn v
    have R := ratio n0
    set p : ℝ × ℝ := (n 1 / n 0, n 2 / n 0)
    set r : ℝ × ℝ := (n 3 / n 0, n 4 / n 0)
    have st : ∀ v, ¬ IsW v → 0 < T p r (x4 K u z q (g (nm s)) v) := fun v hv => by
      have := hn v hv; rw [R] at this; exact pos_of_mul_pos_right this n0.le
    have hp : ∀ t < 7 * m + 2, 0 < sv (7 * m + 2) (Fb.bx ((-5 : ℚ) : ℝ) ((5 : ℚ) : ℝ) (X (nm s))) t p := fun t ht => by
      have := st (.inl (t : ZMod (7 * m + 2))) fun h => h
      rw [x4_eq (good _), T_A, ZMod.val_natCast_of_lt ht] at this
      rw [c1, c2]; exact this
    have hr : ∀ t < 17, 0 < sv 17 (fun r : ℕ => -8 + (r : ℝ)) t r := fun t ht => by
      have := st (.inr (.inl (t : ZMod 17))) fun h => h
      rwa [x4_eq (good _), T_B, ZMod.val_natCast_of_lt ht] at this
    have hc : ∀ k, 0 < T p r (Dc K u (a4 u z q (g (nm s))) (b4 u z q (g (nm s))) k).vec := fun k => by
      have := st (.inr (.inr (.inl k))) fun h => h
      rwa [x4_eq (good _), T_C] at this
    -- in the host
    have hp' : ∀ t < 7 * m + 2, 0 < sv (7 * m + 2) (fun t => α * Fb.bx ((-5 : ℚ) : ℝ) ((5 : ℚ) : ℝ) (X (nm s)) t + d) t (mv α d p) := fun t ht => by
      rw [side_A d α0]; exact mul_pos (by positivity) (hp t ht)
    have eg : (fun r : ℕ => ((r0 + r : ℕ) : ℝ)) = fun r : ℕ => (-8 + (r : ℝ)) + δ := funext fun r => (er r).symm
    have hr' : ∀ t < 17, 0 < sv 17 (fun r : ℕ => ((r0 + r : ℕ) : ℝ)) t (mv 1 δ r) := fun t ht => by
      rw [eg, side_B δ]; exact hr t ht
    have hn' := H.W.hn; have hm' := H.W.hm
    have p1 : PG (7 * m + 2) (fun t => α * Fb.bx ((-5 : ℚ) : ℝ) ((5 : ℚ) : ℝ) (X (nm s)) t + d) (mv α d p) := fun t ht => (hp' t ht).le
    have q1 : PG 17 (fun r => ((r0 + r : ℕ) : ℝ)) (mv 1 δ r) := fun t ht => (hr' t ht).le
    obtain ⟨S1, S2⟩ := (H.emb s).sides (H.W.hf s) hn' H.W.hg hm' p1 q1 (hp' _ (by omega)) (hr' _ (by omega))
    have ps := fun c => (H.emb s).pos (H.W.hf s) hn' H.W.hg hm' c p1 q1
    have pv : 0 < T (mv α d p) (mv 1 δ r) (B s v) := by
      rcases v with t | r | (i | b) | d'
      · show 0 < T _ _ (gvec _ _ _ _ _ (.inl t))
        rw [T_A]
        have x := S1 _ (ZMod.val_lt t)
        split_ifs at x with l
        · rw [x]; exact hp' _ (by omega)
        · exact x
      · show 0 < T _ _ (gvec _ _ _ _ _ (.inr (.inl r)))
        rw [T_B]
        have x := S2 _ (ZMod.val_lt r)
        split_ifs at x with l
        · rw [x]; exact hr' _ (by omega)
        · exact x
      · exact ps (.inl i)
      · show 0 < T _ _ (Etr α d δ (Dc K u (a4 u z q (g (nm s))) (b4 u z q (g (nm s))) b)).vec
        rw [Etr_vec d δ α0, T_th' d δ α0]; exact hc b
      · exact ps (.inr d')
    rw [fre, R]
    refine mul_pos n0 ?_
    rw [← T_sy d δ α0]; exact pv
  have t00 : (0 : ℝ) < tauv 0 := by simp [tauv]
  -- the tables of the facet and of the planes
  let Z0 : Set U := {u | ∃ f, u = .inr (.inl f)}
  let Ze : I → Set U := fun e => {u | (∃ f, u = .inr (.inl f) ∧ inc f e) ∨ u = .inr (.inr e)}
  have hh : ∀ s u, 0 ≤ fr tauv ⬝ᵥ xs s u ∧ (fr tauv ⬝ᵥ xs s u = 0 ↔ u ∈ Z0) := by
    rintro s (v | f | e)
    · have := posB s tauv t00 (core0 _) v
      exact ⟨this.le, fun h => absurd h this.ne', fun ⟨f, h⟩ => by cases h⟩
    · rw [frW, tau_W, gV, w3]
      exact ⟨le_rfl, fun _ => ⟨f, rfl⟩, fun _ => rfl⟩
    · rw [frW, tau_W, gI]
      have := g3 (nm s) e
      exact ⟨this.le, fun h => absurd h this.ne', fun ⟨f, h⟩ => by cases h⟩
  have pp : ∀ s e u, 0 ≤ fr (P (nm s) e) ⬝ᵥ xs s u ∧ (fr (P (nm s) e) ⬝ᵥ xs s u = 0 ↔ u ∈ Ze e) := by
    rintro s e (v | f | e')
    · have := posB s _ (pos _ e) (coreP _ e) v
      exact ⟨this.le, fun h => absurd h this.ne', fun h => by rcases h with ⟨f, h, -⟩ | h <;> cases h⟩
    · rw [frW, gV]
      refine ⟨(tab _ e f).1, (tab _ e f).2.trans ⟨fun h => Or.inl ⟨f, rfl, h⟩, fun h => ?_⟩⟩
      rcases h with ⟨f', h, i⟩ | h
      · have : f = f' := Sum.inl_injective (Sum.inr_injective h)
        rw [this]; exact i
      · cases h
    · rw [frW, gI]
      by_cases ee : e' = e
      · subst ee
        rw [geo_zero (pos _ e').ne']; exact ⟨le_rfl, fun _ => Or.inr rfl, fun _ => rfl⟩
      · have := gn (nm s) e e' ee
        refine ⟨this.le, fun h => absurd h this.ne', fun h => ?_⟩
        rcases h with ⟨f, h, -⟩ | h
        · cases h
        · exact absurd (Sum.inr_injective (Sum.inr_injective h)) ee
  have hx : ∀ s, PU6.HPoly (xs s) := fun s => A.hpoly s
  -- points on the facet
  have fac : ∀ j e, ∃ y, tauv ⬝ᵥ y = 0 ∧ P j e ⬝ᵥ y = 0 ∧ ∀ e', e' ≠ e → 0 < P j e' ⬝ᵥ y := fun j e => by
    obtain ⟨y, a, b⟩ := (star j).fac e
    exact ⟨y, by rw [neg_dotProduct, neg_eq_zero] at a; exact a, b⟩
  have inn : ∀ j, ∃ y, tauv ⬝ᵥ y = 0 ∧ ∀ e, 0 < P j e ⬝ᵥ y := fun j => by
    choose y a b c using fac j
    obtain ⟨e0⟩ := hne
    obtain ⟨f, -⟩ := ex e0
    obtain ⟨e1, e2, ne, -, -⟩ := two f
    refine ⟨∑ e, y e, by rw [dotProduct_sum]; exact Finset.sum_eq_zero fun e _ => a e, fun e => ?_⟩
    rw [dotProduct_sum]
    obtain ⟨e', he'⟩ : ∃ e', e' ≠ e := by
      by_cases h : e1 = e
      · exact ⟨e2, fun h' => ne (h.trans h'.symm)⟩
      · exact ⟨e1, h⟩
    refine Finset.sum_pos' (fun e'' _ => ?_) ⟨e', Finset.mem_univ _, c e' e he'.symm⟩
    by_cases h : e'' = e
    · rw [h]; exact (b e).ge
    · exact (c e'' e (Ne.symm h)).le
  have pull : ∀ s (D : Dual ℝ E5) o, D (xs s (.inr o)) = dv (D.comp θ.toLinearMap) ⬝ᵥ Wv4 (g (nm s) o) := fun s D o => by rw [dv_dot, xW]; rfl
  have back : ∀ (D : Dual ℝ E5) (c : ℝ) n, dv (D.comp θ.toLinearMap) = c • n → D = c • vd (fr n) := fun D c n h => by
    refine LinearMap.ext fun y => ?_
    have : D y = dv (D.comp θ.toLinearMap) ⬝ᵥ θ.symm y := by rw [dv_dot]; show D y = D (θ (θ.symm y)); rw [LinearEquiv.apply_symm_apply]
    rw [this, h, LinearMap.smul_apply, vd_apply, fre, smul_dotProduct]
  have nz : ∀ n : E5, n ≠ 0 → vd (fr n) ≠ 0 := fun n hn h => hn (by
    ext i
    have := LinearMap.congr_fun h (θ (Pi.single i 1))
    rw [vd_apply, fre, LinearEquiv.symm_apply_apply] at this
    simpa using this)
  have h0 : ∀ s, Ext (xs s) Z0 := fun s => by
    have := Ext.of_extreme (hx s) (φ := vd (fr tauv)) (nz _ fun h => by have := congrFun h 0; simp [tauv] at this) (fun u => (hh s u).1) fun D hD => by
      obtain ⟨y, y0, y1⟩ := inn (nm s)
      obtain ⟨c, hc⟩ := span1 (dv (D.comp θ.toLinearMap)) tauv fun y' hy' =>
        zero_on (gen (nm s)) (tab (nm s)) (fun _ => False) y y0 (fun _ h => h.elim) (fun e _ => y1 e) _ (fun f _ => by
          have := hD (.inr (.inl f)) ((hh s _).2.2 ⟨f, rfl⟩)
          rwa [pull, gV] at this) y' hy' fun _ h => h.elim
      exact ⟨c, back D c _ hc⟩
    have e : {u | vd (fr tauv) (xs s u) = 0} = Z0 := Set.ext fun u => (hh s u).2
    rwa [e] at this
  have h1 : ∀ s e, Ext (xs s) (Ze e) := fun s e => by
    have := Ext.of_extreme (hx s) (φ := vd (fr (P (nm s) e))) (nz _ fun h => (pos (nm s) e).ne' (by rw [h]; rfl)) (fun u => (pp s e u).1) fun D hD => by
      obtain ⟨y, y0, y1, y2⟩ := fac (nm s) e
      obtain ⟨a, c, hc⟩ := span2 (dv (D.comp θ.toLinearMap)) tauv (P (nm s) e) fun y' h1 h2 =>
        zero_on (gen (nm s)) (tab (nm s)) (fun e' => e' = e) y y0 (fun _ h => h ▸ y1) (fun e' h => y2 e' h) _ (fun f hf => by
          have := hD (.inr (.inl f)) ((pp s e _).2.2 (Or.inl ⟨f, rfl, hf e rfl⟩))
          rwa [pull, gV] at this) y' h1 fun _ h => h ▸ h2
      have := hD (.inr (.inr e)) ((pp s e _).2.2 (Or.inr rfl))
      rw [pull, hc, gI, add_dotProduct, smul_dotProduct, smul_dotProduct, geo_zero (pos _ e).ne', tau_W, smul_zero, add_zero, smul_eq_mul, mul_eq_zero, or_iff_left (g3 (nm s) e).ne'] at this
      rw [this, zero_smul, zero_add] at hc
      exact ⟨c, back D c _ hc⟩
    have ee : {u | vd (fr (P (nm s) e)) (xs s u) = 0} = Ze e := Set.ext fun u => (pp s e u).2
    rwa [ee] at this
  have inZ : ∀ f e, (Sum.inr (Sum.inl f) : U) ∈ Ze e ↔ inc f e := fun f e => by
    refine ⟨fun h => ?_, fun h => Or.inl ⟨f, rfl, h⟩⟩
    rcases h with ⟨f', h, i⟩ | h
    · have : f = f' := Sum.inl_injective (Sum.inr_injective h)
      rw [this]; exact i
    · cases h
  have inZ' : ∀ e' e, (Sum.inr (Sum.inr e') : U) ∈ Ze e ↔ e' = e := fun e' e => by
    refine ⟨fun h => ?_, fun h => Or.inr (by rw [h])⟩
    rcases h with ⟨f', h, i⟩ | h
    · cases h
    · exact Sum.inr_injective (Sum.inr_injective h)
  have SV : ∃ (S : Type) (_ : Fintype S) (f : Basic E Hs → S → E5) (Z : Option I ⊕ S → U → Prop), (∀ y, Pol (xs (cs y)) (fct (-fr tauv) (fun e => fr (P y e)) (f y))) ∧ (∀ y g u, fct (-fr tauv) (fun e => fr (P y e)) (f y) g ⬝ᵥ xs (cs y) u = 0 ↔ Z g u) ∧
      (∀ y z, -fr tauv ⬝ᵥ z = 0 → (∀ e, 0 ≤ fr (P y e) ⬝ᵥ z) → ∀ σ, 0 ≤ f y σ ⬝ᵥ z) ∧ (∀ u u', Z (.inl none) u → (∀ e, Z (.inl (some e)) u → Z (.inl (some e)) u') → u' = u) ∧
      ∀ (w : U → E5) (t : S → E5), (∀ σ u, 0 ≤ t σ ⬝ᵥ w u ∧ (t σ ⬝ᵥ w u = 0 ↔ Z (.inr σ) u)) →
        ∃ (y : Basic E Hs) (Ψ : E5 ≃ₗ[ℝ] E5) (c : U → ℝ), (∀ u, 0 < c u ∧ w u = c u • Ψ (xs (cs y) u)) ∧ ∀ L : Subfield ℝ, (∀ u a, w u a ∈ L) → ∀ i, y.1 i ∈ L := by
    refine served_ofS (K := Basic E Hs) (nm y0) (ov := fun y L => ∀ i, y.1 i ∈ L) (fun j => xs (cs j)) (Set.range Sum.inl) Z0 Ze (fun j => hx _) (fun j j' φ h => A.lat (cs j) (cs j') φ h) (fun j u => by rw [neg_neg]; exact hh _ u) (fun j => h0 _)
      (fun j e u => by have := pp (cs j) e u; rwa [nc] at this) (fun j e => h1 _ e) (fun e e' h => ?_) (fun e h => ?_) ?_ ?_ ?_ (fun j y hy hy' => ?_) (fun j y hy => ?_)
    · exact (inZ' e e').1 (h ▸ (inZ' e e).2 rfl)
    · have : (Sum.inr (Sum.inr e) : U) ∈ Z0 := h ▸ (inZ' e e).2 rfl
      obtain ⟨f, hf⟩ := this; cases hf
    · rintro _ ⟨f, rfl⟩ ⟨v, hv⟩; cases hv
    · rintro e _ (⟨f, rfl, -⟩ | rfl) ⟨v, hv⟩ <;> cases hv
    · rintro _ u' ⟨f, rfl⟩ h
      obtain ⟨e1, e2, ne, i1, i2⟩ := two f
      have m1 := h e1 ((inZ f e1).2 i1)
      have m2 := h e2 ((inZ f e2).2 i2)
      rcases m1 with ⟨f', rfl, -⟩ | rfl
      · have := incI f f' fun e he => (inZ f' e).1 (h e ((inZ f e).2 he))
        rw [this]
      · exact absurd ((inZ' e1 e2).1 m2) ne
    · -- generation of the facet
      have a1 : tauv ⬝ᵥ θ.symm y = 0 := by rw [neg_dotProduct, neg_eq_zero, fre] at hy; exact hy
      obtain ⟨c, c0, hc⟩ := gen j (θ.symm y) a1 fun e => by have := hy' e; rwa [fre] at this
      refine ⟨Sum.elim (fun _ => 0) (Sum.elim c fun _ => 0), ?_, ?_, ?_⟩
      · rintro (v | f | e)
        exacts [le_rfl, c0 f, le_rfl]
      · rintro (v | f | e) h
        exacts [rfl, absurd ⟨f, rfl⟩ h, rfl]
      · rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr, zero_smul, Finset.sum_const_zero, zero_add, add_zero]
        rw [← LinearEquiv.apply_symm_apply θ y, hc, map_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [map_smul, xW, gV, nc]
    · -- the lock
      have inc' := (H.emb y0).G.hf
      obtain ⟨s', Ψ, c, h⟩ := conf_lock A (by
        intro p
        refine ⟨.inl p.1.1, (A.cv y0 p (.inl p.1.1)).2.1 ?_⟩
        show T _ _ (gvec _ _ _ _ _ (.inl p.1.1)) = 0
        rw [T_A]
        exact (sv_pt inc' (by omega) (ZMod.val_lt _) (ZMod.val_lt _)).2.2 (Or.inl rfl)) (fun j => ⟨.inr (.inr (.inl (.inr (j, true)))), rfl⟩) (cs j) y fun φ h1 ⟨v, h2⟩ => hy φ h1 ⟨.inl v, ⟨v, rfl⟩, h2⟩
      refine ⟨nm s', Ψ, c, fun u => by rw [cn]; exact h u, fun L hw => (fld s' L).1 fun a => ?_⟩
      obtain ⟨l, hl⟩ := (hx s').pos
      exact gv_down (C := Sum.elim (C s') fun k => Etr α d δ (Dc K u (a4 u z q (g (g2 s'))) (b4 u z q (g (g2 s'))) k)) (H.K.nm.good s') (H.K.nm.card s') Ψ (w := fun v => y (.inl v)) (k := fun v => c (.inl v)) (fun v => h (.inl v)) (l := dv l) (fun v => by rw [dv_dot]; exact hl (.inl v)) L (fun v a => hw _ _) _ (mem_XF.2 ⟨a, rfl⟩)
  obtain ⟨S, fS, f, Z, k1, k2, k3, k4, k5⟩ := SV
  -- the fields
  have up : ∀ u, ∃ κ : Basic E Hs → ℝ, (∀ y, 0 < κ y) ∧ ∀ a, Reg E Hs fun y => κ y * xs (cs y) u a := fun u => by
    refine ⟨fun _ => 1, fun _ => one_pos, fun a => ?_⟩
    simp only [one_mul]
    have nc' : ∀ y, g2 (cs y) = y := nc
    obtain ⟨rX, rC⟩ := regc cs nc'
    revert a
    rcases u with v | o
    · intro a
      refine gv_R (fun y => H.K.nm.good (cs y)) (fun y => H.K.nm.card (cs y)) (alg_fp E Hs) (fun t ht => col_R H.K.nm cs (alg_fp E Hs) rX ht) (fun i j => ?_) v a
      rcases i with i | k
      · exact rC i j
      · show Reg E Hs fun y => (Etr α d δ (Dc K u (a4 u z q (g (g2 (cs y)))) (b4 u z q (g (g2 (cs y)))) k)).vec j
        simp only [nc']
        have e := fun y => congrFun (Etr_vec d δ α0 (Dc K u (a4 u z q (g y)) (b4 u z q (g y)) k)) j
        simp only [e]
        exact th_R α0 rat3 (fun a => cap_reg Pn hK hu hz alg good k a) j
    · intro a
      have nc2 : ∀ y, nm (cs y) = y := nc
      simp only [xW, nc2]
      exact th_R α0 rat3 (fun a => wv_reg (alg o) a) a
  have big : N ≤ Fintype.card U := by
    have e : Fintype.card (ZMod (N1 + Fintype.card Λ + 100 + 1)) ≤ Fintype.card U :=
      Fintype.card_le_of_injective (fun t => (Sum.inl (Sum.inl t) : U)) fun a b h => Sum.inl_injective (Sum.inl_injective h)
    rw [ZMod.card] at e; omega
  have FS : FServedR E Hs N (fun _ => -fr tauv) (fun j e => fr (P j e)) := ⟨U, S, inferInstance, fS, fun y => xs (cs y), f, Z, big, k1, k2, k3, k4, up, k5⟩
  let Mθ : Matrix (Fin 5) (Fin 5) ℝ := LinearMap.toMatrix' θ.toLinearMap
  have Mt : ∀ y, Mθ *ᵥ y = θ y := fun y => LinearMap.toMatrix'_mulVec θ.toLinearMap y
  refine gl_R FS (M := fun _ => Mθ) (fun _ => ?_) (fun i j => reg_rat ?_) (fun _ => 1) (fun _ _ => 1) (fun _ => one_pos) (fun _ _ => one_pos)
    (fun j y => by rw [one_mul, Mt, neg_dotProduct, neg_dotProduct, fre, LinearEquiv.symm_apply_apply]) fun j e y => by rw [one_mul, Mt, fre, LinearEquiv.symm_apply_apply]
  · have : IsUnit (LinearMap.toMatrix' θ.toLinearMap).det := by rw [LinearMap.det_toMatrix']; exact LinearEquiv.isUnit_det' θ
    exact this.ne_zero
  · have e : Mθ i j = θ (Pi.single j 1) i := by rw [← Mt, mulVec_single_one]; rfl
    rw [e]
    exact isRat_iff.2 (th_L α0 (isRat_iff.1 rat3.1) (isRat_iff.1 rat3.2.1) (isRat_iff.1 rat3.2.2) (fun a => by
      by_cases k : a = j
      · rw [k, Pi.single_eq_same]; exact one_mem _
      · rw [Pi.single_eq_of_ne k]; exact zero_mem _) i)

end PT4.Fm
