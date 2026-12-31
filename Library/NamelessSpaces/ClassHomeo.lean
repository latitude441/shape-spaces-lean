/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.NamelessSpaces.EveryReal
public import Library.Polytopes.TwoMirrors
public import Library.Universal.Normal
public import Library.Universal.Imp

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # Nameless spaces: class homeo

An extract: this file holds only a part of the declarations of a larger file. -/

namespace PL.N2

open Module Matrix

open PU6 (IsPolytope IsFace IsCombIso IsProjIso)

open PT4Fin (hom Eh IsFacet isFacet_iff face_vertex finrank_Eh)

open PT4.G (Real Cls cl)

open scoped Classical

section

variable {m : ℕ} {V : Type} [Fintype V]

theorem dl_cont {T : Type} [TopologicalSpace T] {x : T → V → Fin (m + 1) → ℝ} (hx : Continuous x) (c : Fin (m + 1) → V) {z : T → Eh (m + 1)} (hz : Continuous z) : Continuous fun t => dl (x t) c (z t) := by
  have e : ∀ a, Continuous fun t => x t a := fun a => (continuous_apply a).comp hx
  simp only [dl_apply]
  refine Continuous.matrix_det (continuous_pi fun i => ?_)
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Mt_last]
    exact (continuous_snd.comp hz).sub ((continuous_fst.comp hz).smul (e _))
  · simp only [Mt_cs]
    exact (e _).sub (e _)

theorem HF_cont {T : Type} [TopologicalSpace T] {x : T → V → Fin (m + 1) → ℝ} (hx : Continuous x) (Z : Set V) (z : Eh (m + 1)) : Continuous fun t => HF (x t) Z z := by
  have h : ∀ t, HF (x t) Z z = ∑ k : V, if k ∈ Z then 0 else ∑ c : Fin (m + 1) → V, if ∀ i, c i ∈ Z then dl (x t) c (hom (x t) k) * dl (x t) c z else 0 := fun t => by
    unfold HF
    rw [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases q : k ∈ Z
    · rw [ite_eq_left q, ite_eq_left q]; rfl
    · rw [ite_eq_right q, ite_eq_right q, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun c _ => ?_
      split_ifs <;> simp
  simp only [h]
  refine continuous_finsetSum _ fun k _ => continuous_if_const _ (fun _ => continuous_const) fun _ => ?_
  refine continuous_finsetSum _ fun c _ => continuous_if_const _ (fun _ => (dl_cont hx c (continuous_const.prodMk ((continuous_apply k).comp hx))).mul (dl_cont hx c continuous_const)) fun _ => continuous_const

end

section

variable {ι : Type} [Fintype ι] {E : Type} [AddCommGroup E] [Module ℝ E]

/-- a frame gives a basis of `E` -/
theorem Fr.basis {W : Set ι} {h : ι → Dual ℝ E} {one τ : Dual ℝ E} {e f : E} (F : Fr W h one τ e f) :
    ∃ d : ι → E, (∀ i ∈ W, ∀ j ∈ W, h j (d i) = if j = i then 1 else 0) ∧ (∀ i ∈ W, one (d i) = 0 ∧ τ (d i) = 0) ∧
      ∃ B : Basis (W ⊕ Fin 2) ℝ E, ∀ i, B i = Sum.elim (fun i : W => d i.1) ![e, f] i := by
  choose! d d1 d2 d3 d4 using F.dual
  have dd : ∀ i ∈ W, ∀ j ∈ W, h j (d i) = if j = i then 1 else 0 := fun i hi j hj => by
    split_ifs with q; exacts [by rw [q, d1 i hi], d2 i hi j hj q]
  refine ⟨d, dd, fun i hi => ⟨d3 i hi, d4 i hi⟩, ?_⟩
  set x : W ⊕ Fin 2 → E := Sum.elim (fun i : W => d i.1) ![e, f] with hx
  have li : LinearIndependent ℝ x := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fintype.sum_sum_type, Fin.sum_univ_two] at hg
    simp only [hx, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
    have k1 : ∀ i : W, g (.inl i) = 0 := fun i => by
      have := congrArg (h i.1) hg
      rw [map_add, map_add, map_sum, map_smul, map_smul, F.he _ i.2, F.hf _ i.2, map_zero, Finset.sum_eq_single i] at this
      · rw [map_smul, dd _ i.2 _ i.2, ite_eq_left rfl] at this; simpa using this
      · intro j _ q
        rw [map_smul, dd _ j.2 _ i.2, ite_eq_right fun r => q (Subtype.ext r.symm), smul_zero]
      · exact fun q => absurd (Finset.mem_univ i) q
    simp only [k1, zero_smul, Finset.sum_const_zero, zero_add] at hg
    have k2 := congrArg one hg
    have k3 := congrArg τ hg
    rw [map_add, map_smul, map_smul, F.e1, F.f1, map_zero] at k2
    rw [map_add, map_smul, map_smul, F.eτ, F.fτ, map_zero] at k3
    rintro (i | i)
    · exact k1 i
    · fin_cases i
      · simpa using k2
      · simpa using k3
  have sp : ⊤ ≤ Submodule.span ℝ (Set.range x) := fun z _ => by
    obtain ⟨α, β, hz⟩ := F.ker (z - ∑ i : W, h i.1 z • d i.1) fun j hj => by
      rw [map_sub, map_sum, Finset.sum_eq_single (⟨j, hj⟩ : W)]
      · rw [map_smul, dd _ hj _ hj, ite_eq_left rfl, smul_eq_mul, mul_one, sub_self]
      · intro i _ q
        rw [map_smul, dd _ i.2 _ hj, ite_eq_right fun r => q (Subtype.ext r.symm), smul_zero]
      · exact fun q => absurd (Finset.mem_univ _) q
    have m1 : ∀ i, x i ∈ Submodule.span ℝ (Set.range x) := fun i => Submodule.subset_span ⟨i, rfl⟩
    rw [sub_eq_iff_eq_add.1 hz]
    exact add_mem (add_mem (Submodule.smul_mem _ _ (m1 (.inr 0))) (Submodule.smul_mem _ _ (m1 (.inr 1)))) (sum_mem fun i _ => Submodule.smul_mem _ _ (m1 (.inl i)))
  exact ⟨Basis.mk li sp, fun i => Basis.mk_apply li sp i⟩

/-- `det (φ_i(x_j))` for a list `x` of vectors is the determinant in the basis `B` times that of `x` -/
theorem det_vec {κ : Type} [Fintype κ] [DecidableEq κ] (B : Basis κ ℝ E) (φ : κ → Dual ℝ E) (x : κ → E) :
    (Matrix.of fun i j => φ i (x j)).det = (Matrix.of fun i j => φ i (B j)).det * (Matrix.of fun i j => B.repr (x j) i).det := by
  rw [← Matrix.det_mul]
  congr 1
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply]
  conv_lhs => rw [← B.sum_repr (x j), map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul, mul_comm]

/-- the determinant of the forms `H ⊃ l` and two cuts at a frame -/
theorem det_cuts {W : Set ι} {h : ι → Dual ℝ E} {one τ : Dual ℝ E} {e f : E} (F : Fr W h one τ e f) {d : ι → E} (d1 : ∀ i ∈ W, ∀ j ∈ W, h j (d i) = if j = i then 1 else 0)
    {c : W → ℝ} {p p' : Dual ℝ E} {g g' ε k k' : ℝ} (hp : p e = g * -ε ∧ p f = g * -(ε * k)) (hp' : p' e = g' * -ε ∧ p' f = g' * -(ε * k')) (φ : W ⊕ Fin 2 → E → ℝ)
    (h1 : ∀ i z, φ (.inl i) z = c i * h i.1 z) (h2 : ∀ z, φ (.inr 0) z = p z) (h3 : ∀ z, φ (.inr 1) z = p' z) :
    (Matrix.of fun i j => φ i (Sum.elim (fun i : W => d i.1) ![e, f] j)).det = (∏ i, c i) * (g * g' * (ε * ε * (k' - k))) := by
  have : (Matrix.of fun i j => φ i (Sum.elim (fun i : W => d i.1) ![e, f] j)) = Matrix.fromBlocks (Matrix.diagonal c) 0 (Matrix.of fun i j => φ (.inr i) (d j.1)) !![p e, p f; p' e, p' f] := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp only [Matrix.of_apply, Sum.elim_inl, Matrix.fromBlocks_apply₁₁, h1, d1 _ j.2 _ i.2, Matrix.diagonal_apply, Subtype.ext_iff]
      split_ifs <;> simp
    · simp only [Matrix.of_apply, Sum.elim_inr, Matrix.fromBlocks_apply₁₂, h1]
      fin_cases j
      · simp [F.he _ i.2]
      · simp [F.hf _ i.2]
    · rfl
    · fin_cases i <;> fin_cases j <;> simp [h2, h3]
  rw [this, Matrix.det_fromBlocks_zero₁₂, Matrix.det_diagonal, Matrix.det_fin_two_of, hp.1, hp.2, hp'.1, hp'.2]
  ring

end

variable {m n : ℕ} {G V : Type} [Group G] [MulAction G V] [Fintype V] {S : Set (Fin n → ℝ)} [MulAction G S]

variable {X : S → V → Fin (m + 1) → ℝ} {V0 : Set V} {ρ : G →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ} {D : CutData G X V0} {ω N : ℕ}

/-- `s(g)`: `h(gv, a) = (hgv, a)`, and the action on the vertices of `X_y` outside `V₀` -/
def sg (C : Carrier ρ X V0) (H : HostSys ρ D ω N) (g : G) : Equiv.Perm (Nm H) where
  toFun i := match i with
    | .inl a => .inl ⟨g • a.1, fun q => a.2 (by have := C.inv0 g⁻¹ _ q; rwa [inv_smul_smul] at this)⟩
    | .inr q => .inr (g * q.1, q.2)
  invFun i := match i with
    | .inl a => .inl ⟨g⁻¹ • a.1, fun q => a.2 (by have := C.inv0 g _ q; rwa [smul_inv_smul] at this)⟩
    | .inr q => .inr (g⁻¹ * q.1, q.2)
  left_inv i := by rcases i with a | ⟨h, q⟩ <;> simp
  right_inv i := by rcases i with a | ⟨h, q⟩ <;> simp

section

variable [Fintype G] (C : Carrier ρ X V0) {H : HostSys ρ D ω N} (P : Glued H)

include C

theorem vec_smul (g : G) (y : S) (i : Nm H) : vec H (g • y) (sg C H g i) = ac (ρ g).1 (vec H y i) := by
  rcases i with a | ⟨h, o, a⟩
  · show hom (X (g • y)) (g • a.1) = ac _ (hom (X y) a.1)
    rw [ac_hom, ← C.equi]
  · show ac (ρ (g * h)).1 ((H.host o).R ((g * h)⁻¹ • g • y) a) = ac (ρ g).1 (ac (ρ h).1 ((H.host o).R (h⁻¹ • y) a))
    rw [ac_mul, ← mul_smul, _root_.mul_inv_rev, inv_mul_cancel_right]

/-- `g (P_y)_a = (P_{gy})_{s(g)a}` -/
theorem P_smul (g : G) (y : S) (i : Nm H) : hom (P.P (g • y)) (sg C H g i) = ac (ρ g).1 (hom (P.P y) i) := by
  obtain ⟨c, c0, h⟩ := P.P_vec y i
  obtain ⟨c', c0', h'⟩ := P.P_vec (g • y) (sg C H g i)
  rw [vec_smul, h, map_smul] at h'
  have k : c * 1 = c' * 1 := congrArg Prod.fst h'
  rw [mul_one, mul_one] at k
  subst k
  exact (smul_right_injective _ c0.ne' h').symm

/-- `s(g)` is an automorphism of `P` -/
theorem sg_comb (hn : ∀ (g : G) (y : S), nsq (g • y).1 = nsq y.1) (g : G) (y : S) : IsCombIso (P.P y) (P.P y) (sg C H g) := by
  have h1 : IsProjIso (P.P y) (P.P (g • y)) (sg C H g) := ⟨acE ρ g, fun _ => 1, fun i => ⟨one_pos, by rw [one_smul]; exact (P_smul C P g y i).symm⟩⟩
  exact PT4.G.comb_trans (PT4.G.proj_comb' h1) (P_comb C hn P (g • y) y)

/-- `P_y` as a realization of `P` -/
def RP (hn : ∀ (g : G) (y : S), nsq (g • y).1 = nsq y.1) (y0 y : S) : Real (P.P y0) := ⟨P.P y, P.poly y, P_comb C hn P y0 y⟩

/-! ### 4. A free edge gives a continuous inverse -/
omit C [Fintype G] in
/-- a free edge that is one of the chosen edges -/
theorem free_edge (C : Carrier ρ X V0) (D : CutData G X V0) : ∃ v w, Eg X V0 v w ∧ D.rep s(v, w) = (v, w) ∧ D.mv s(v, w) = 1 ∧ turn G (D.rep s(v, w)) = none := by
  obtain ⟨v, w, e, free⟩ := C.G4
  set g := D.mv s(v, w) with hg
  set p := D.rep s(v, w) with hp
  have hm : s(g • p.1, g • p.2) = s(v, w) := D.mv_rep v w e
  have ep : Eg X V0 p.1 p.2 := D.edge v w e
  have r1 : D.rep s(p.1, p.2) = p := by rw [← D.orbit _ _ ep g, hm]
  have smul_sym : ∀ (k : G) {a b c d : V}, s(a, b) = s(c, d) → s(k • a, k • b) = s(k • c, k • d) := fun k {a b c d} q => by
    rcases Sym2.eq_iff.1 q with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [rfl, Sym2.eq_swap]
  have fr : ∀ s : G, s(s • p.1, s • p.2) = s(p.1, p.2) → s = 1 := fun s hs => by
    refine conj_eq_one_iff.1 (free (g * s * g⁻¹) ?_)
    rw [← smul_sym (g * s * g⁻¹) hm, ← mul_smul, ← mul_smul, inv_mul_cancel_right, mul_smul, mul_smul]
    exact (smul_sym g hs).trans hm
  refine ⟨p.1, p.2, ep, r1, ?_, ?_⟩
  · have := D.mv_rep _ _ ep
    rw [r1] at this; exact fr _ this
  · rw [r1]; unfold turn
    rw [dite_eq_right]; rintro ⟨s, s1, s2⟩; exact s1 (fr s s2)

omit C [Fintype G] [Fintype V] [MulAction G V] in
theorem free_idx : ∀ t : Option G, t = none → ∃ (r0 r1 r2 : Idx n t) (rc : Option (Fin n) → Idx n t), ∀ y : S, slo t r0 y = 0 ∧ slo t r1 y = 1 / 4 ∧ slo t r2 y = 1 / 2 ∧ ∀ i, slo t (rc i) y = (6 + bb y.1 i) / 8 := by
  rintro _ rfl
  exact ⟨.c0, .c1, .c2, .co, fun y => ⟨rfl, rfl, rfl, fun i => rfl⟩⟩

omit C [Fintype G] in
theorem Ec_frame (D : CutData G X V0) {v w : V} (h1 : D.mv s(v, w) = 1) (h2 : D.rep s(v, w) = (v, w)) (r) (y : S) {z : Eh (m + 1)} (hz : ∀ Z, Fc X Z → v ∈ Z → w ∈ Z → HF (X y) Z z = 0) :
    D.Ec ρ s(v, w) r y z = -(D.ep y * (LinearMap.fst ℝ ℝ (Fin (m + 1) → ℝ) z + D.κ * slo (turn G (D.rep s(v, w))) r y * ta (X y v) (X y w) z)) := by
  have k : ∀ (p : V × V) (hp : p = (v, w)) (r : Idx n (turn G p)), D.Eo p r y z = -(D.ep y * (LinearMap.fst ℝ ℝ (Fin (m + 1) → ℝ) z + D.κ * slo (turn G p) r y * ta (X y v) (X y w) z)) := by
    rintro _ rfl r
    exact Ct_ker _ _ _ fun Z hZ => hz Z hZ.1 hZ.2.1 hZ.2.2
  rw [← k _ h2 r]
  show D.Eo _ r ((D.mv s(v, w))⁻¹ • y) (ac (ρ (D.mv s(v, w))⁻¹).1 z) = _
  rw [h1, inv_one, one_smul, ac_one]

omit C [Fintype G] [Fintype V] [MulAction G V] in
theorem arith (a b c d e x y : ℝ) : a * (b * c * (d * d * (e * x - e * y))) = b * c * (a * (d * d * e) * (x - y)) := by ring

/-- the point `y` is a continuous function of the realization `w ~ P_y` -/
theorem point_cont (nf : NoFix ρ S) (hn : ∀ (g : G) (y : S), nsq (g • y).1 = nsq y.1) (y0 : S) (θ : Real (P.P y0) → S) (hθ : ∀ w, IsProjIso (P.P (θ w)) w.1 (Equiv.refl _)) : Continuous θ := by
  obtain ⟨v, w, e, e1, e2, e3⟩ := free_edge C D
  obtain ⟨r0, r1, r2, rc, hr⟩ := free_idx (n := n) (S := S) _ e3
  obtain ⟨W, hW⟩ : ∃ W : Set (Set V), {Z | Fc X Z ∧ v ∈ Z ∧ w ∈ Z} = W := ⟨_, rfl⟩
  have F0 := frame C e y0
  rw [hW] at F0
  obtain ⟨-, -, -, B, -⟩ := F0.basis
  obtain ⟨g, o, hv'⟩ := H.orb v e.1
  let R := Idx n (turn G (D.rep s(v, w)))
  let cu : R → FN D := fun r => .inr ⟨s(v, w), r⟩
  let φ : Real (P.P y0) → R → R → W ⊕ Fin 2 → Dual ℝ (Eh (m + 1)) := fun u r r' => Sum.elim (fun Z => HF u.1 (FM H (.inl Z.1) y0)) ![HF u.1 (FM H (cu r) y0), HF u.1 (FM H (cu r') y0)]
  let Dw : R → R → Real (P.P y0) → ℝ := fun r r' u => (Matrix.of fun i j => φ u r r' i (B j)).det
  have cD : ∀ r r', Continuous (Dw r r') := fun r r' => by
    refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
    have hx : Continuous fun u : Real (P.P y0) => u.1 := continuous_subtype_val
    rcases i with Z | i
    · exact HF_cont hx _ _
    · fin_cases i
      · exact HF_cont hx _ _
      · exact HF_cont hx _ _
  have val : ∀ u, ∃ (t : ℝ) (γ : R → ℝ) (l : ℝ), l ≠ 0 ∧ (∀ r, γ r ≠ 0) ∧ ∀ r r', Dw r r' u * t = γ r * γ r' * (l * (slo _ r' (θ u) - slo _ r (θ u))) := fun u => by
    set y := θ u with hy
    obtain ⟨Ψ, k, hk⟩ := hθ u
    have hc : ∀ y, IsCombIso (P.P y) u.1 (Equiv.refl _) := fun y => by
      have := PT4.G.comb_trans (P_comb C hn P y y0) u.2.2; exact this
    have at' : At u.1 g o y Ψ := fun a => by
      obtain ⟨c, c0, e⟩ := P.P_vec y (.inr (g, ⟨o, a⟩))
      exact ⟨c * k (.inr (g, ⟨o, a⟩)), mul_pos c0 (hk _).1, by rw [e, map_smul, ← smul_smul]; exact congrArg (c • ·) (hk _).2⟩
    have fo : ∀ p, p ∈ IN D v → ∃ c : ℝ, 0 < c ∧ ∀ z, HF u.1 (FM H p y0) (Ψ z) = c * fm ρ D p y z := fun p hp => by
      rw [FM_const C hn p y0 y]
      exact (at_form C hn P u.2.1 hc at' p (by rw [hv']; exact hp)).2
    have F := frame C e y
    rw [hW] at F
    have mW : ∀ Z, Z ∈ W ↔ Fc X Z ∧ v ∈ Z ∧ w ∈ Z := fun Z => by rw [← hW]; exact Iff.rfl
    obtain ⟨d, d1, d2, -⟩ := F.basis
    choose! c c0 h1 using fun Z (hZ : Z ∈ W) => fo (.inl Z) ⟨((mW Z).1 hZ).1, ((mW Z).1 hZ).2.1⟩
    choose γ γ0 h2 using fun r : R => fo (cu r) ⟨Sym2.mem_mk_left _ _, v, w, e, rfl⟩
    refine ⟨(Matrix.of fun i j => B.repr (Ψ (Sum.elim (fun i : W => d i.1) ![(1 / 2 : ℝ) • (hom (X y) v + hom (X y) w), (1 / 2 : ℝ) • (hom (X y) w - hom (X y) v)] j)) i).det, γ, (∏ i : W, c i.1) * (D.ep y * D.ep y * D.κ), ?_, fun r => (γ0 r).ne', fun r r' => ?_⟩
    · exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => (c0 _ i.2).ne') (mul_pos (mul_pos (D.ep_pos y) (D.ep_pos y)) D.κ0).ne'
    · have ce : ∀ r, HF u.1 (FM H (cu r) y0) (Ψ ((1 / 2 : ℝ) • (hom (X y) v + hom (X y) w))) = γ r * -D.ep y ∧ HF u.1 (FM H (cu r) y0) (Ψ ((1 / 2 : ℝ) • (hom (X y) w - hom (X y) v))) = γ r * -(D.ep y * (D.κ * slo _ r y)) := fun r => by
        rw [h2, h2]
        have a1 : fm ρ D (cu r) y ((1 / 2 : ℝ) • (hom (X y) v + hom (X y) w)) = _ := Ec_frame D e2 e1 r y fun Z a b c => F.he Z ((mW Z).2 ⟨a, b, c⟩)
        have a2 : fm ρ D (cu r) y ((1 / 2 : ℝ) • (hom (X y) w - hom (X y) v)) = _ := Ec_frame D e2 e1 r y fun Z a b c => F.hf Z ((mW Z).2 ⟨a, b, c⟩)
        rw [a1, a2, F.e1, F.eτ, F.f1, F.fτ]
        constructor <;> ring
      have := det_cuts F d1 (c := fun i => c i.1) (p := HF u.1 (FM H (cu r) y0) ∘ₗ Ψ.toLinearMap) (p' := HF u.1 (FM H (cu r') y0) ∘ₗ Ψ.toLinearMap) (ce r) (ce r') (fun i z => φ u r r' i (Ψ z))
        (fun i z => h1 i.1 i.2 z) (fun _ => rfl) (fun _ => rfl)
      refine (det_vec B (φ u r r') (fun j => Ψ (Sum.elim (fun i : W => d i.1) ![(1 / 2 : ℝ) • (hom (X y) v + hom (X y) w), (1 / 2 : ℝ) • (hom (X y) w - hom (X y) v)] j))).symm.trans ?_
      exact this.trans (arith _ _ _ _ _ _ _)
  have bnd : ∀ (y : S) i, -1 ≤ bb y.1 i := fun y i => by
    have p : 0 < 1 + nsq y.1 := by have := nsq_nonneg y.1; linarith
    rcases i with _ | i
    · exact le_trans (by norm_num) (div_pos one_pos p).le
    · simp only [bb]
      rw [le_div_iff₀ p]
      have : y.1 i ^ 2 ≤ nsq y.1 := Finset.single_le_sum (f := fun i => y.1 i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)
      nlinarith [sq_nonneg (y.1 i + 1), sq_nonneg (y.1 i)]
  -- the cross ratios
  have χ : ∀ i u, Dw r1 (rc i) u * Dw r0 r2 u ≠ 0 ∧ 4 * (Dw r0 (rc i) u * Dw r1 r2 u) - 2 * (Dw r1 (rc i) u * Dw r0 r2 u) ≠ 0 ∧
      bb (θ u).1 i = 8 * (Dw r0 (rc i) u * Dw r1 r2 u) / (4 * (Dw r0 (rc i) u * Dw r1 r2 u) - 2 * (Dw r1 (rc i) u * Dw r0 r2 u)) - 6 := fun i u => by
    obtain ⟨t, γ, l, l0, γ0, h⟩ := val u
    obtain ⟨s0, s1, s2, s3⟩ := hr (θ u)
    have b := bnd (θ u) i
    have k1 := h r0 (rc i); have k2 := h r1 r2; have k3 := h r1 (rc i); have k4 := h r0 r2
    rw [s0, s3] at k1; rw [s1, s2] at k2; rw [s1, s3] at k3; rw [s0, s2] at k4
    have t0 : t ≠ 0 := by
      rintro rfl
      rw [mul_zero] at k4
      exact mul_ne_zero (mul_ne_zero (γ0 _) (γ0 _)) (mul_ne_zero l0 (by norm_num)) k4.symm
    set K := γ r0 * γ r1 * γ r2 * γ (rc i) * (l * l) with hK
    have K0 : K ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (γ0 _) (γ0 _)) (γ0 _)) (γ0 _)) (mul_ne_zero l0 l0)
    set β := bb (θ u).1 i with hβ
    have A : (Dw r0 (rc i) u * Dw r1 r2 u) * (t * t) = K * ((6 + β) / 8 * (1 / 4)) := by linear_combination (Dw r1 r2 u * t) * k1 + (γ r0 * γ (rc i) * (l * ((6 + β) / 8 - 0))) * k2
    have B' : (Dw r1 (rc i) u * Dw r0 r2 u) * (t * t) = K * (((6 + β) / 8 - 1 / 4) * (1 / 2)) := by linear_combination (Dw r0 r2 u * t) * k3 + (γ r1 * γ (rc i) * (l * ((6 + β) / 8 - 1 / 4))) * k4
    have n1 : Dw r1 (rc i) u * Dw r0 r2 u ≠ 0 := fun q => by
      rw [q, zero_mul] at B'
      exact mul_ne_zero K0 (mul_ne_zero (by intro q; linarith) (by norm_num)) B'.symm
    have C' : (4 * (Dw r0 (rc i) u * Dw r1 r2 u) - 2 * (Dw r1 (rc i) u * Dw r0 r2 u)) * (t * t) = K * (1 / 4) := by linear_combination 4 * A - 2 * B'
    have n2 : 4 * (Dw r0 (rc i) u * Dw r1 r2 u) - 2 * (Dw r1 (rc i) u * Dw r0 r2 u) ≠ 0 := fun q => by
      rw [q, zero_mul] at C'
      exact mul_ne_zero K0 (by norm_num) C'.symm
    refine ⟨n1, n2, ?_⟩
    rw [eq_sub_iff_add_eq, eq_div_iff n2]
    refine mul_right_cancel₀ (mul_ne_zero t0 t0) ?_
    linear_combination (β + 6) * C' - 8 * A
  have cb : ∀ i, Continuous fun u => bb (θ u).1 i := fun i => by
    simp only [fun u => (χ i u).2.2]
    exact ((continuous_const.mul ((cD _ _).mul (cD _ _))).div ((continuous_const.mul ((cD _ _).mul (cD _ _))).sub (continuous_const.mul ((cD _ _).mul (cD _ _)))) fun u => (χ i u).2.1).sub continuous_const
  have b0 : ∀ y : S, bb y.1 none ≠ 0 := fun y => (div_pos one_pos (by have := nsq_nonneg y.1; linarith)).ne'
  refine continuous_induced_rng.2 (continuous_pi fun i => ?_)
  have : ∀ u, (θ u).1 i = bb (θ u).1 (some i) / bb (θ u).1 none := fun u => by
    have p : 1 + nsq (θ u).1 ≠ 0 := by have := nsq_nonneg (θ u).1; positivity
    simp only [bb]; field_simp
  show Continuous fun u => (θ u).1 i
  simp only [this]
  exact (cb _).div (cb _) fun u => b0 _

end

/-- SOURCE: "The map Θ : 𝓜(P) → S with Θ([w]) = y for w ~ P_y is a homeomorphism, and Θ(s(g)c) = g Θ(c) for all classes c and all g ∈ G."
HAND PROOF. By Lemma `lem:every` each class is the class of `P_y` for exactly one `y`, so `y ↦ [P_y]` is a bijection `S → 𝓜(P)`, with the inverse `Θ`. It is continuous, as the vertices of `P_y` are regular in `y`. For the continuity of `Θ` take a chosen free edge `l` (G4). For forms `p, p'` let `[p, p']` be the determinant of the forms of the facets `H ⊃ l` and of
`p`, `p'` in a fixed basis of `E`. For a realization `w ~ P_y` with the linear bijection `Ψ` the forms of the facets `M_p` of `w`, composed with `Ψ`, are positive multiples of the forms `p[y]`. In the basis of `E` that consists of the dual vectors `x_H`, the middle `e` and the half difference `f` of the ends of `l` the determinant has the blocks `1` and
`(-ε, -εκη_r; -ε, -εκη_{r'})`. So `[E^r, E^{r'}] = γ_r γ_{r'} λ(η_{r'} - η_r)` with factors `γ_r > 0`, `λ ≠ 0`. With the slopes `0, 1/4, 1/2` this gives `χ_r = [E^1,E^r][E^2,E^3]/([E^2,E^r][E^1,E^3]) = η_r/(2(η_r - 1/4))` and `η_r = χ_r/(4χ_r - 2)`; the denominators are not `0`, since `η_r = (6 + b_i)/8 > 1/4`.
The determinants are polynomials in the coordinates of `w`. So `b(y)` and `y` depend continuously on `w`, and `Θ` is continuous on the quotient `𝓜(P)`.
If `w ~ P_y`, then `(P_{gy})_{s(g)a} = g(P_y)_a` and `(s(g)w)_{s(g)a} = w_a` give `s(g)w ~ P_{gy}`.
FIDELITY. The setup is that of `every_realization` (Lemma 3.6): the carrier, the cuts, the hosts and the glued polytopes `P_y` with their table of facets are hypotheses, as in the text before the lemma; the table is quoted there from [MF, Step 4.h]. `Cls (P y₀)` is `𝓜(P)`: the realizations of `P` modulo `~`, with the quotient topology of the subspace topology. `S` has the topology of
`ℝⁿ`. `s(g)c` is `act`: the class of the realization `a ↦ w (s(g)⁻¹ a)`; `sg_comb` proves `s(g) ∈ Aut(P)`. The first clause fixes `Θ`: `Θ[w] = y` for each `w ~ P_y`. No difference to the printed statement besides the setup as hypotheses. -/
theorem realization_space_homeo [Fintype G] (C : Carrier ρ X V0) (nf : NoFix ρ S) (hn : ∀ (g : G) (y : S), nsq (g • y).1 = nsq y.1) {H : HostSys ρ D ω N} (P : Glued H) (y0 : S) :
    ∃ Θ : Cls (P.P y0) ≃ₜ S, (∀ (w : Real (P.P y0)) (y : S), IsProjIso (P.P y) w.1 (Equiv.refl _) → Θ (cl w) = y) ∧
      ∀ (g : G) (c : Cls (P.P y0)), Θ (PT4.W10.act (PT4.G.comb_symm (sg_comb C P hn g y0)) c) = g • Θ c := by
  have ev := every_realization C nf hn P y0
  have bij : Function.Bijective fun y => cl (RP C P hn y0 y) := by
    constructor
    · intro y y' h
      have h : IsProjIso (P.P y) (P.P y') (Equiv.refl _) := PT4.G.cl_eq.1 h
      exact (ev (RP C P hn y0 y')).unique h (PT4.G.proj_refl _)
    · intro c
      obtain ⟨w, rfl⟩ := PT4.G.cl_surj c
      obtain ⟨y, hy, -⟩ := ev w
      exact ⟨y, PT4.G.cl_eq.2 hy⟩
  let Θ := (Equiv.ofBijective _ bij).symm
  have sp : ∀ (w : Real (P.P y0)) (y : S), IsProjIso (P.P y) w.1 (Equiv.refl _) → Θ (cl w) = y := fun w y h => by
    rw [Equiv.symm_apply_eq]
    exact (PT4.G.cl_eq.2 h).symm
  have sp' : ∀ w : Real (P.P y0), IsProjIso (P.P (Θ (cl w))) w.1 (Equiv.refl _) := fun w => by
    obtain ⟨y, hy, -⟩ := ev w
    rw [sp w y hy]; exact hy
  refine ⟨⟨Θ, (PT4.Topo.cl_quot _).continuous_iff.2 (point_cont C P nf hn y0 (fun w => Θ (cl w)) sp'), ?_⟩, sp, fun g c => ?_⟩
  · show Continuous fun y => cl (RP C P hn y0 y)
    refine (PT4.Topo.cl_cont _).comp (continuous_induced_rng.2 (continuous_pi fun i => continuous_pi fun k => ?_))
    exact PT4.Topo.reg_cont continuous_subtype_val (P.reg i k)
  · obtain ⟨w, rfl⟩ := PT4.G.cl_surj c
    refine sp _ _ ?_
    obtain ⟨Ψ, k, hk⟩ := sp' w
    refine ⟨(acE ρ g).symm.trans Ψ, fun i => k ((sg C H g).symm i), fun i => ⟨(hk _).1, ?_⟩⟩
    obtain ⟨j, rfl⟩ := (sg C H g).surjective i
    show Ψ (ac (ρ g⁻¹).1 (hom (P.P (g • Θ (cl w))) (sg C H g j))) = k ((sg C H g).symm (sg C H g j)) • hom w.1 ((sg C H g).symm (sg C H g j))
    rw [P_smul, ac_mul, inv_mul_cancel, ac_one, Equiv.symm_apply_apply]
    exact (hk j).2

end PL.N2
