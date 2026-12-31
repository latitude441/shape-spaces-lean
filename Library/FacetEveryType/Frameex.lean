/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetEveryType.Limit
public import Library.FacetEveryType.StarVert
public import Library.FacetEveryType.Pins

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

Each star has a linear frame in which it lies well in the window.
Let (h;p) be the star, x f its vertices (`starVert`), u the vector of `up`: h.u < 0 < p e.u.
(1) CHART. Let S be the form with S.u = 0 and S = sum of the p e on ker h. S > 0 on Phi minus 0 (`pt`). Take y0 in ker h with S.y0 = 1. `chart`: there is a linear f : R^5 -> R^3 with f u = 0, f y0 = 0, that is a coordinate system of ker h, S = 0. So a point y of ker h with S.y = 1 is the same as the point f y of R^3.
(2) FURTHER VECTORS (`beyond`). `fac` gives y_e in ker h, 0 on p e and > 0 on the other forms. Let y* be the sum of the y_e; it is > 0 on all forms (there are at least two). g_e = y_e - s y* has p e.g_e = - s p e.y* < 0, and for small s > 0 also p e.g_e + p e'.g_e > 0 for e' /= e, and S.g_e > 0. Divide by S.g_e.
(3) POLYTOPE (`poly`). The points f(x f / S(x f)) and f(g_e) are the vertices of a 3-polytope: g_e is cut off by p e; the vertex f is cut off by the sum of the p e with e in f: this is 0 at f, > 0 at the other vertices (`incI`), and > 0 at each g_e (if e is not in f all terms are > 0; if e is in f there is one more e' in f, and p e.g_e + p e'.g_e > 0). They span: a form of ker h that is 0 at all vertices is 0 on Phi, so on ker h.
(4) PINS. `pinsFour` for these points F gives l, K, gap, u, z, q, good for the numbers (l^2 F0, l F1, l F2, 0).
(5) FRAME. L1 y = (-19 S.y - l f1 y + h.y/h.u, l^2 f0 y, S.y + l f1 y, l f2 y, S.y). Then h.y = (h.u) (tauv . L1 y), L1 u = (1,0,0,0,0), and L1 y = Wv4 (l^2 f0, l f1, l f2, 0) for y in ker h with S.y = 1. So Q = push L1 p has Q e 0 = p e.u > 0. For M > 0 let L y = L1 y + (1/(1+M) - 1) (tauv . L1 y) (1,0,0,0,0). Then h.y = - a tauv . L y with a = - (1+M) h.u > 0, L = L1 on ker h, and push L p e = Q e + M Q e 0 tauv.
(6) `far`: for large M the numbers with `geo` are good, all planes are > 0 on sides, rows and caps, and the slopes are no pins. The conditions at hat (G e) do not depend on M: P e . Wv4 (hat (G e')) = p e . g_e'. They are p e.g_e < 0 < p e.g_e', and `sep`: with A = p e.g_e, B = p e'.g_e', C = p e.g_e', D = p e'.g_e we have A, B < 0, A + D > 0, B + C > 0, so A B < C D.

Notes on the statements. Inputs: `PT4.Pb.starVert`, `PT4.Pb.pinsFour`. No cited theorem, no table.

=== STATEMENTS
* frame1 : The frame for M = 0
-/

/-! # Facet every type: frameex

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology

namespace PT4.Pe

open PT4.Fv PT4.Pa PT4.Pb PT4.Pc

open PT4.Fk (dv dv_dot vd vd_apply)

/-! ## 1. The chart -/
theorem chart {h u S y0 : E5} (hu : h ⬝ᵥ u ≠ 0) (Su : S ⬝ᵥ u = 0) (hy : h ⬝ᵥ y0 = 0) (Sy : S ⬝ᵥ y0 = 1) :
    ∃ (f : E5 →ₗ[ℝ] (Fin 3 → ℝ)) (J : (Fin 3 → ℝ) →ₗ[ℝ] E5), f u = 0 ∧ (∀ v, h ⬝ᵥ J v = 0 ∧ S ⬝ᵥ J v = 0 ∧ f (J v) = v) ∧ ∀ y, y = ((h ⬝ᵥ y) / (h ⬝ᵥ u)) • u + (S ⬝ᵥ y) • y0 + J (f y) := by
  let W : Submodule ℝ E5 := LinearMap.ker (vd h) ⊓ LinearMap.ker (vd S)
  have memW : ∀ y, y ∈ W ↔ h ⬝ᵥ y = 0 ∧ S ⬝ᵥ y = 0 := fun y => Iff.rfl
  let pr : E5 →ₗ[ℝ] E5 := LinearMap.id - (vd h).smulRight ((h ⬝ᵥ u)⁻¹ • u) - (vd S).smulRight y0
  have pra : ∀ y, pr y = y - (h ⬝ᵥ y) • (h ⬝ᵥ u)⁻¹ • u - (S ⬝ᵥ y) • y0 := fun y => rfl
  have prW : ∀ y, pr y ∈ W := fun y => by
    rw [memW, pra]
    simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul, hy, Sy, Su]
    constructor
    · field_simp; ring
    · ring
  have prw : ∀ y ∈ W, pr y = y := fun y k => by
    rw [memW] at k; rw [pra, k.1, k.2, zero_smul, zero_smul, sub_zero, sub_zero]
  let pw : E5 →ₗ[ℝ] W := pr.codRestrict W prW
  let C : E5 ≃ₗ[ℝ] ℝ × ℝ × W :=
    { toFun := fun y => (h ⬝ᵥ y, S ⬝ᵥ y, pw y)
      map_add' := fun a b => by simp only [dotProduct_add, map_add]; rfl
      map_smul' := fun c a => by simp only [dotProduct_smul, map_smul]; rfl
      invFun := fun t => t.1 • (h ⬝ᵥ u)⁻¹ • u + t.2.1 • y0 + (t.2.2 : E5)
      left_inv := fun y => by
        show (h ⬝ᵥ y) • (h ⬝ᵥ u)⁻¹ • u + (S ⬝ᵥ y) • y0 + pr y = y
        rw [pra]; abel
      right_inv := fun t => by
        obtain ⟨a, b, w, hw⟩ := t
        have k := (memW w).1 hw
        have e1 : h ⬝ᵥ (a • (h ⬝ᵥ u)⁻¹ • u + b • y0 + w) = a := by
          simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, hy, k.1]; field_simp; ring
        have e2 : S ⬝ᵥ (a • (h ⬝ᵥ u)⁻¹ • u + b • y0 + w) = b := by
          simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, Su, Sy, k.2]; ring
        refine Prod.ext e1 (Prod.ext e2 (Subtype.ext ?_))
        show pr (a • (h ⬝ᵥ u)⁻¹ • u + b • y0 + w) = w
        rw [pra, e1, e2]; abel }
  have fr : finrank ℝ W = 3 := by
    have := C.finrank_eq
    rw [finrank_prod, finrank_prod, finrank_self] at this
    simp at this; omega
  let e : W ≃ₗ[ℝ] (Fin 3 → ℝ) := LinearEquiv.ofFinrankEq W (Fin 3 → ℝ) (by rw [fr]; simp)
  refine ⟨e.toLinearMap ∘ₗ pw, W.subtype ∘ₗ e.symm.toLinearMap, ?_, fun v => ?_, fun y => ?_⟩
  · have : pw u = 0 := Subtype.ext (by
      show pr u = 0
      rw [pra, Su, smul_smul, mul_inv_cancel₀ hu, one_smul, zero_smul, sub_self, sub_zero])
    show e (pw u) = 0
    rw [this, map_zero]
  · have k := (e.symm v).2
    refine ⟨((memW _).1 k).1, ((memW _).1 k).2, ?_⟩
    show e (pw (e.symm v : E5)) = v
    have : pw (e.symm v : E5) = e.symm v := Subtype.ext (prw _ k)
    rw [this, e.apply_symm_apply]
  · show y = _ + ((e.symm (e (pw y)) : W) : E5)
    rw [e.symm_apply_apply]
    show y = _ + pr y
    rw [pra, div_eq_mul_inv, mul_smul]; abel

/-! ## 2. The polytope -/
theorem poly {O : Type} {h u S y0 : E5} {f : E5 →ₗ[ℝ] (Fin 3 → ℝ)} {J : (Fin 3 → ℝ) →ₗ[ℝ] E5} (hJ : ∀ v, h ⬝ᵥ J v = 0 ∧ S ⬝ᵥ J v = 0 ∧ f (J v) = v)
    (de : ∀ y, y = ((h ⬝ᵥ y) / (h ⬝ᵥ u)) • u + (S ⬝ᵥ y) • y0 + J (f y)) (ne : Nonempty O) {y : O → E5} (hy : ∀ o, h ⬝ᵥ y o = 0) (Sy : ∀ o, S ⬝ᵥ y o = 1)
    (sep : ∀ o, ∃ n : E5, ∀ o', o' ≠ o → n ⬝ᵥ y o < n ⬝ᵥ y o') (spn : ∀ n : E5, (∀ o, n ⬝ᵥ y o = 0) → ∀ v, h ⬝ᵥ v = 0 → n ⬝ᵥ v = 0) : PU6.IsPolytope fun o => f (y o) := by
  have dy : ∀ o (n : E5), n ⬝ᵥ y o = n ⬝ᵥ y0 + n ⬝ᵥ J (f (y o)) := fun o n => by
    conv_lhs => rw [de (y o), hy, Sy, zero_div, zero_smul, zero_add, one_smul, dotProduct_add]
  constructor
  · obtain ⟨o0⟩ := ne
    rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _ ⟨_, Set.mem_range_self o0⟩]
    by_contra k
    obtain ⟨φ, φ0, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 k)
    have c : ∀ o, φ (f (y o)) = φ (f (y o0)) := fun o => by
      have : φ (f (y o) - f (y o0)) = 0 := hφ (vsub_mem_vectorSpan ℝ (Set.mem_range_self o) (Set.mem_range_self o0))
      rw [map_sub] at this; linarith
    let n : E5 := dv (φ ∘ₗ f) - φ (f (y o0)) • S
    have nv : ∀ v, n ⬝ᵥ v = φ (f v) - φ (f (y o0)) * (S ⬝ᵥ v) := fun v => by
      rw [sub_dotProduct, smul_dotProduct, dv_dot]; rfl
    refine φ0 (LinearMap.ext fun v => ?_)
    have := spn n (fun o => by rw [nv, Sy, c, mul_one, sub_self]) (J v) (hJ v).1
    rw [nv, (hJ v).2.1, (hJ v).2.2, mul_zero, sub_zero] at this
    exact this
  · rw [convexIndependent_iff_notMem_convexHull_sdiff]
    intro o s k
    obtain ⟨n, hn⟩ := sep o
    let φ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := vd n ∘ₗ J
    have c : Convex ℝ {v | φ (f (y o)) < φ v} := convex_halfSpace_gt φ.isLinear _
    have := convexHull_min (s := (fun o => f (y o)) '' (s \ {o})) (by
      rintro _ ⟨o', ho', rfl⟩
      have a := hn o' ho'.2
      rw [dy, dy] at a
      show n ⬝ᵥ J (f (y o)) < n ⬝ᵥ J (f (y o'))
      linarith) c k
    exact lt_irrefl (φ (f (y o))) this

/-! ## 3. The further vectors -/
theorem beyond {I : Type} [Fintype I] {h S : E5} {p : I → E5} (St : Star h p) (two : ∀ e : I, ∃ e', e' ≠ e) (hS : ∀ y, h ⬝ᵥ y = 0 → S ⬝ᵥ y = ∑ e, p e ⬝ᵥ y) :
    ∃ g : I → E5, ∀ e, h ⬝ᵥ g e = 0 ∧ S ⬝ᵥ g e = 1 ∧ p e ⬝ᵥ g e < 0 ∧ ∀ e', e' ≠ e → 0 < p e ⬝ᵥ g e + p e' ⬝ᵥ g e := by
  choose y y1 y2 y3 using St.fac
  have yn : ∀ e e', 0 ≤ p e' ⬝ᵥ y e := fun e e' => by
    by_cases k : e' = e
    · subst k; exact (y2 _).ge
    · exact (y3 e e' k).le
  obtain ⟨c, hc⟩ : ∃ c, c = ∑ e, y e := ⟨_, rfl⟩
  have c1 : h ⬝ᵥ c = 0 := by rw [hc, dotProduct_sum]; exact Finset.sum_eq_zero fun e _ => y1 e
  have c2 : ∀ e, 0 < p e ⬝ᵥ c := fun e => by
    obtain ⟨e', k⟩ := two e
    rw [hc, dotProduct_sum]
    exact Finset.sum_pos' (fun i _ => yn i e) ⟨e', Finset.mem_univ _, y3 e' e k.symm⟩
  have Sy : ∀ e, 0 < S ⬝ᵥ y e := fun e => by
    obtain ⟨e', k⟩ := two e
    rw [hS _ (y1 e)]
    exact Finset.sum_pos' (fun i _ => yn e i) ⟨e', Finset.mem_univ _, y3 e e' k⟩
  suffices H : ∀ e, ∃ g : E5, h ⬝ᵥ g = 0 ∧ S ⬝ᵥ g = 1 ∧ p e ⬝ᵥ g < 0 ∧ ∀ e', e' ≠ e → 0 < p e ⬝ᵥ g + p e' ⬝ᵥ g by
    choose g hg using H; exact ⟨g, hg⟩
  intro e
  have E1 : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < S ⬝ᵥ y e - s * (S ⬝ᵥ c) :=
    ((show Continuous fun s : ℝ => S ⬝ᵥ y e - s * (S ⬝ᵥ c) by fun_prop).tendsto 0).eventually (lt_mem_nhds (by simpa using Sy e))
  have E2 : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ e', e' ≠ e → 0 < p e' ⬝ᵥ y e - s * (p e ⬝ᵥ c + p e' ⬝ᵥ c) := eventually_all.2 fun e' => by
    by_cases k : e' = e
    · exact Eventually.of_forall fun s a => absurd k a
    · exact (((show Continuous fun s : ℝ => p e' ⬝ᵥ y e - s * (p e ⬝ᵥ c + p e' ⬝ᵥ c) by fun_prop).tendsto 0).eventually (lt_mem_nhds (by simpa using y3 e e' k))).mono fun s a _ => a
  obtain ⟨s, ⟨s1, s2⟩, s0⟩ := (((E1.and E2).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))).exists
  have s0 : 0 < s := s0
  have v : ∀ n : E5, n ⬝ᵥ (y e - s • c) = n ⬝ᵥ y e - s * (n ⬝ᵥ c) := fun n => by rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have t0 : 0 < (S ⬝ᵥ (y e - s • c))⁻¹ := inv_pos.2 (by rw [v]; exact s1)
  have t1 : (S ⬝ᵥ (y e - s • c))⁻¹ * (S ⬝ᵥ (y e - s • c)) = 1 := inv_mul_cancel₀ (inv_pos.1 t0).ne'
  generalize (S ⬝ᵥ (y e - s • c))⁻¹ = t at t0 t1
  refine ⟨t • (y e - s • c), ?_, ?_, ?_, fun e' k => ?_⟩
  · rw [dotProduct_smul, v, y1, c1, mul_zero, sub_zero, smul_zero]
  · rw [dotProduct_smul, smul_eq_mul]; exact t1
  · rw [dotProduct_smul, smul_eq_mul, v, y2, zero_sub]
    exact mul_neg_of_pos_of_neg t0 (neg_lt_zero.2 (mul_pos s0 (c2 e)))
  · rw [dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_add, v, v, y2]
    refine mul_pos t0 ?_
    linarith [s2 e' k]

/-! ## 4. A star in another frame -/
theorem push_dot (L : E5 ≃ₗ[ℝ] E5) {I : Type} (p : I → E5) (e : I) (y : E5) : push L p e ⬝ᵥ L y = p e ⬝ᵥ y := by
  show dv _ ⬝ᵥ _ = _
  rw [dv_dot]
  show vd (p e) (L.symm (L y)) = _
  rw [L.symm_apply_apply]; rfl

theorem star_push {I : Type} [Fintype I] {h : E5} {p : I → E5} (St : Star h p) (L : E5 ≃ₗ[ℝ] E5) {a : ℝ} (a0 : 0 < a) (hL : ∀ y, h ⬝ᵥ y = -(a * (tauv ⬝ᵥ L y))) : Star (-tauv) (push L p) := by
  have sj : ∀ Y : E5, ∃ y, Y = L y := fun Y => ⟨L.symm Y, (L.apply_symm_apply Y).symm⟩
  have t : ∀ y, -tauv ⬝ᵥ L y = a⁻¹ * (h ⬝ᵥ y) := fun y => by rw [hL, neg_dotProduct]; field_simp
  have t0 : ∀ y, -tauv ⬝ᵥ L y = 0 ↔ h ⬝ᵥ y = 0 := fun y => by rw [t, mul_eq_zero, or_iff_right (inv_ne_zero a0.ne')]
  refine ⟨fun Y h1 h2 => ?_, fun Y Y0 h1 h2 r c hc hs => ?_, fun e => ?_, ?_⟩
  · obtain ⟨y, rfl⟩ := sj Y
    rw [St.pt y ((t0 y).1 h1) fun e => by rw [← push_dot L]; exact h2 e, map_zero]
  · obtain ⟨y, rfl⟩ := sj Y
    simp only [push_dot] at h2 hc
    have := St.ind y (fun k => Y0 (by rw [k, map_zero])) ((t0 y).1 h1) h2 (r * a⁻¹) c hc (dotProduct_eq_zero _ fun v => by
      have := congrArg (· ⬝ᵥ L v) hs
      simp only [add_dotProduct, smul_dotProduct, sum_dotProduct, zero_dotProduct, push_dot, t, smul_eq_mul] at this
      simp only [add_dotProduct, smul_dotProduct, sum_dotProduct, smul_eq_mul]
      rw [← this]; ring)
    exact ⟨(mul_eq_zero.1 this.1).resolve_right (inv_ne_zero a0.ne'), this.2⟩
  · obtain ⟨y, y1, y2, y3⟩ := St.fac e
    exact ⟨L y, (t0 y).2 y1, by rw [push_dot]; exact y2, fun e' k => by rw [push_dot]; exact y3 e' k⟩
  · obtain ⟨y, y1, y2⟩ := St.up
    exact ⟨L y, by rw [t]; exact mul_neg_of_pos_of_neg (inv_pos.2 a0) y1, fun e => by rw [push_dot]; exact y2 e⟩

/-! ## 5. The frame -/
noncomputable def nb (l : ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ := ![l ^ 2 * v 0, l * v 1, l * v 2]

/-- the frame for M = 0 -/
theorem frame1 {h u S y0 : E5} (hu : h ⬝ᵥ u ≠ 0) (Su : S ⬝ᵥ u = 0) {f : E5 →ₗ[ℝ] (Fin 3 → ℝ)} {J : (Fin 3 → ℝ) →ₗ[ℝ] E5} (fu : f u = 0)
    (de : ∀ y, y = ((h ⬝ᵥ y) / (h ⬝ᵥ u)) • u + (S ⬝ᵥ y) • y0 + J (f y)) {l : ℝ} (l0 : l ≠ 0) :
    ∃ L : E5 ≃ₗ[ℝ] E5, (∀ y, h ⬝ᵥ y = (h ⬝ᵥ u) * (tauv ⬝ᵥ L y)) ∧ L u = Pi.single 0 1 ∧ ∀ y, h ⬝ᵥ y = 0 → S ⬝ᵥ y = 1 → L y = Wv4 (hat (nb l (f y))) := by
  let A : E5 →ₗ[ℝ] E5 :=
    { toFun := fun y => ![-19 * (S ⬝ᵥ y) - l * f y 1 + (h ⬝ᵥ u)⁻¹ * (h ⬝ᵥ y), l ^ 2 * f y 0, S ⬝ᵥ y + l * f y 1, l * f y 2, S ⬝ᵥ y]
      map_add' := fun a b => by ext i; fin_cases i <;> simp [dotProduct_add] <;> ring
      map_smul' := fun c a => by ext i; fin_cases i <;> simp [dotProduct_smul] <;> ring }
  have Aa : ∀ y, A y = ![-19 * (S ⬝ᵥ y) - l * f y 1 + (h ⬝ᵥ u)⁻¹ * (h ⬝ᵥ y), l ^ 2 * f y 0, S ⬝ᵥ y + l * f y 1, l * f y 2, S ⬝ᵥ y] := fun _ => rfl
  have ta : ∀ y, h ⬝ᵥ y = (h ⬝ᵥ u) * (tauv ⬝ᵥ A y) := fun y => by
    rw [dot5 tauv, Aa]; simp only [tauv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; field_simp; ring
  have inj : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y k
    have t := ta y
    rw [k, dotProduct_zero, mul_zero] at t
    rw [Aa] at k
    have e4 : S ⬝ᵥ y = 0 := congrFun k 4
    have e1 : l ^ 2 * f y 0 = 0 := congrFun k 1
    have e2 : S ⬝ᵥ y + l * f y 1 = 0 := congrFun k 2
    have e3 : l * f y 2 = 0 := congrFun k 3
    rw [e4, zero_add] at e2
    have f0 : f y = 0 := by
      ext i; fin_cases i
      · exact (mul_eq_zero.1 e1).resolve_left (pow_ne_zero 2 l0)
      · exact (mul_eq_zero.1 e2).resolve_left l0
      · exact (mul_eq_zero.1 e3).resolve_left l0
    rw [de y, t, e4, f0]; simp
  refine ⟨LinearEquiv.ofInjectiveEndo A inj, ta, ?_, fun y y1 y2 => ?_⟩
  · show A u = _
    rw [Aa, fu, Su, inv_mul_cancel₀ hu]
    ext i; fin_cases i <;> simp
  · show A y = _
    rw [Aa, y1, y2]
    ext i; fin_cases i <;> simp [Wv4, hat, nb]

/-- the frame for all M -/
theorem frame2 {h u : E5} (L1 : E5 ≃ₗ[ℝ] E5) (h1 : ∀ y, h ⬝ᵥ y = (h ⬝ᵥ u) * (tauv ⬝ᵥ L1 y)) {M : ℝ} (M0 : 0 < M) :
    ∃ L : E5 ≃ₗ[ℝ] E5, (∀ y, h ⬝ᵥ y = -(-(h ⬝ᵥ u) * (1 + M) * (tauv ⬝ᵥ L y))) ∧ (∀ y, h ⬝ᵥ y = 0 → h ⬝ᵥ u ≠ 0 → L y = L1 y) ∧
      ∀ (I : Type) (p : I → E5), push L p = fun e => push L1 p e + (M * push L1 p e 0) • tauv := by
  have M1 : 1 + M ≠ 0 := by positivity
  have s1 : ∀ (c : ℝ) (n : E5), n ⬝ᵥ (c • (Pi.single 0 1 : E5)) = c * n 0 := fun c n => by rw [dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul]
  let D : E5 ≃ₗ[ℝ] E5 :=
    { toFun := fun v => v + (((1 + M)⁻¹ - 1) * (tauv ⬝ᵥ v)) • (Pi.single 0 1 : E5)
      map_add' := fun a b => by rw [dotProduct_add]; module
      map_smul' := fun c a => by rw [dotProduct_smul, smul_eq_mul, RingHom.id_apply]; module
      invFun := fun v => v + (M * (tauv ⬝ᵥ v)) • (Pi.single 0 1 : E5)
      left_inv := fun v => by
        show v + _ • (Pi.single 0 1 : E5) + (M * (tauv ⬝ᵥ (v + _ • (Pi.single 0 1 : E5)))) • (Pi.single 0 1 : E5) = v
        rw [dotProduct_add, s1, tau0, add_assoc, ← add_smul]
        have : ((1 + M)⁻¹ - 1) * (tauv ⬝ᵥ v) + M * (tauv ⬝ᵥ v + ((1 + M)⁻¹ - 1) * (tauv ⬝ᵥ v) * 1) = 0 := by field_simp; ring
        rw [this, zero_smul, add_zero]
      right_inv := fun v => by
        show v + _ • (Pi.single 0 1 : E5) + (((1 + M)⁻¹ - 1) * (tauv ⬝ᵥ (v + _ • (Pi.single 0 1 : E5)))) • (Pi.single 0 1 : E5) = v
        rw [dotProduct_add, s1, tau0, add_assoc, ← add_smul]
        have : M * (tauv ⬝ᵥ v) + ((1 + M)⁻¹ - 1) * (tauv ⬝ᵥ v + M * (tauv ⬝ᵥ v) * 1) = 0 := by field_simp; ring
        rw [this, zero_smul, add_zero] }
  have Da : ∀ v, D v = v + (((1 + M)⁻¹ - 1) * (tauv ⬝ᵥ v)) • (Pi.single 0 1 : E5) := fun _ => rfl
  have Ds : ∀ v, D.symm v = v + (M * (tauv ⬝ᵥ v)) • (Pi.single 0 1 : E5) := fun _ => rfl
  refine ⟨L1.trans D, fun y => ?_, fun y y0 u0 => ?_, fun I p => funext fun e => ?_⟩
  · show _ = -(_ * (tauv ⬝ᵥ D (L1 y)))
    rw [Da, dotProduct_add, s1, tau0, h1 y]; field_simp; ring
  · show D (L1 y) = _
    have : tauv ⬝ᵥ L1 y = 0 := (mul_eq_zero.1 ((h1 y).symm.trans y0)).resolve_left u0
    rw [Da, this, mul_zero, zero_smul, add_zero]
  · refine dotProduct_eq _ _ fun v => ?_
    show dv _ ⬝ᵥ v = _
    rw [dv_dot]
    show p e ⬝ᵥ L1.symm (D.symm v) = _
    have a : ∀ w, p e ⬝ᵥ L1.symm w = push L1 p e ⬝ᵥ w := fun w => by rw [← push_dot L1 p e, L1.apply_symm_apply]
    rw [a, Ds, dotProduct_add, s1, add_dotProduct, smul_dotProduct, smul_eq_mul]; ring

end PT4.Pe
