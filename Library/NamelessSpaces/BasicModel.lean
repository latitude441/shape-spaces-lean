/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.SymmetryExactAnyDim.States

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # Nameless spaces: basic model

An extract: this file holds only a part of the declarations of a larger file. -/

open MvPolynomial PT4.G

namespace PL.N1

section

variable {G ν : Type} [Group G] [Finite G] [Finite ν] {S : Set (ν → ℝ)} [MulAction G S]

theorem lem_model_types (hG : ∀ g : G, PT4.Equi.BasicMap (S := S) fun y => ((g • y : S) : ν → ℝ)) (κ₁ : ℝ) (hκ : IsAlgebraic ℚ κ₁) :
    ∃ (st : Type) (_ : Finite st) (T : Set (st → ℝ)) (π : G →* Equiv.Perm st) (ι : S ≃ₜ T), Basic T ∧ IsClosed T ∧ (∀ (g : G) (x : st → ℝ), x ∈ T ↔ (fun i => x ((π g).symm i)) ∈ T) ∧
      (∀ (g : G) (y : S) i, (ι (g • y)).1 i = (ι y).1 ((π g).symm i)) ∧ (∀ n : ν, ∃ i : st, ∀ x : T, (ι.symm x).1 n = x.1 i) ∧ ∃ j, ∀ x ∈ T, x j = κ₁ := by
  classical
  choose gc κ' fκ e ec B using hG
  choose E P hEP using B
  let gr : ∀ g : G, S → ν ⊕ (κ' g ⊕ ν) → ℝ := fun g y => Sum.elim y.1 (Sum.elim (e g y) (g • y : S).1)
  have hgr : ∀ g (x : ν ⊕ (κ' g ⊕ ν) → ℝ), x ∈ Set.range (gr g) ↔ (∀ f ∈ E g, aeval x f = 0) ∧ ∀ f ∈ P g, 0 < aeval x f := fun g x => Set.ext_iff.1 (hEP g) x
  let Q : G × G → Type := fun p => κ' p.1 ⊕ {f // f ∈ P p.1}
  let st : Type := (G × ν) ⊕ ((Σ p : G × G, Q p) ⊕ Unit)
  let F : S → st → ℝ := fun y => Sum.elim (fun p => (p.1 • y : S).1 p.2) (Sum.elim (fun q => match q with | ⟨p, .inl k⟩ => e p.1 (p.2 • y) k | ⟨p, .inr f⟩ => (aeval (gr p.1 (p.2 • y)) f.1)⁻¹) fun _ => κ₁)
  let u : ∀ p : G × G, ν ⊕ (κ' p.1 ⊕ ν) → st := fun p => Sum.elim (fun n => .inl (p.2, n)) (Sum.elim (fun k => .inr (.inl ⟨p, .inl k⟩)) fun n => .inl (p.1 * p.2, n))
  have uF : ∀ p y, (fun i => F y (u p i)) = gr p.1 (p.2 • y) := fun p y => funext fun n => by
    rcases n with n | k | n
    · rfl
    · rfl
    · show ((p.1 * p.2) • y : S).1 n = (p.1 • p.2 • y : S).1 n; rw [mul_smul]
  -- the conditions
  let CE : ∀ p : G × G, Set (st → ℝ) := fun p => {x | ∀ f : {f // f ∈ E p.1}, aeval (fun i => x (u p i)) f.1 = 0}
  let CP : ∀ p : G × G, Set (st → ℝ) := fun p => {x | ∀ f : {f // f ∈ P p.1}, x (.inr (.inl ⟨p, .inr f⟩)) * aeval (fun i => x (u p i)) f.1 = 1 ∧ 0 < x (.inr (.inl ⟨p, .inr f⟩))}
  let T : Set (st → ℝ) := {x | (∀ p, x ∈ CE p ∧ x ∈ CP p) ∧ x (.inr (.inr ())) = κ₁}
  have ren : ∀ (p : G × G) (f : MvPolynomial (ν ⊕ (κ' p.1 ⊕ ν)) ℚ) (x : st → ℝ), aeval x (rename (u p) f) = aeval (fun i => x (u p i)) f := fun p f x => by rw [aeval_rename]; rfl
  have TF : ∀ x, x ∈ T ↔ ∃ y : S, x = F y := fun x => by
    constructor
    · rintro ⟨hC, hk⟩
      have h1 : ∀ p, (fun i => x (u p i)) ∈ Set.range (gr p.1) := fun p => (hgr _ _).2 ⟨fun f hf => (hC p).1 ⟨f, hf⟩, fun f hf => by
        have := (hC p).2 ⟨f, hf⟩
        exact pos_of_mul_pos_right (this.1 ▸ one_pos) this.2.le⟩
      choose y hy using h1
      have a1 : ∀ p n, (y p).1 n = x (.inl (p.2, n)) := fun p n => congrFun (hy p) (.inl n)
      have a2 : ∀ p k, e p.1 (y p) k = x (.inr (.inl ⟨p, .inl k⟩)) := fun p k => congrFun (hy p) (.inr (.inl k))
      have a3 : ∀ p n, (p.1 • y p : S).1 n = x (.inl (p.1 * p.2, n)) := fun p n => congrFun (hy p) (.inr (.inr n))
      have yh : ∀ g h, y (g, h) = h • y (1, 1) := fun g h => Subtype.ext (funext fun n => by
        have h3 : (h • y (h, 1) : S).1 n = x (.inl (h * 1, n)) := a3 (h, 1) n
        have h4 : y (h, 1) = y (1, 1) := Subtype.ext (funext fun n => (a1 (h, 1) n).trans (a1 (1, 1) n).symm)
        rw [← h4, h3, mul_one]; exact a1 (g, h) n)
      refine ⟨y (1, 1), funext fun i => ?_⟩
      rcases i with ⟨h, n⟩ | ⟨⟨g, h⟩, (k | f)⟩ | k
      · show x (.inl (h, n)) = (h • y (1, 1) : S).1 n; rw [← yh 1 h]; exact (a1 (1, h) n).symm
      · show _ = e g (h • y (1, 1)) k; rw [← yh g h]; exact (a2 (g, h) k).symm
      · show _ = (aeval (gr g (h • y (1, 1))) f.1)⁻¹
        rw [← yh g h, hy (g, h)]
        exact eq_inv_of_mul_eq_one_left ((hC (g, h)).2 f).1
      · exact hk
    · rintro ⟨y, rfl⟩
      refine ⟨fun p => ⟨fun f => ?_, fun f => ?_⟩, rfl⟩
      · rw [uF]; exact ((hgr p.1 _).1 ⟨_, rfl⟩).1 f.1 f.2
      · have := ((hgr p.1 _).1 ⟨p.2 • y, rfl⟩).2 f.1 f.2
        rw [uF]
        exact ⟨inv_mul_cancel₀ this.ne', inv_pos.2 this⟩
  have Tb : Basic T := by
    have b1 : Basic {x : st → ℝ | ∀ p : G × G, x ∈ CE p ∩ CP p} := PT4.Equi.Basic.iInter fun p => PT4.Equi.Basic.inter
      ⟨(E p.1).image (rename (u p)), ∅, by ext x; simp [CE, ren]⟩
      ⟨Finset.univ.image fun f : {f // f ∈ P p.1} => X (.inr (.inl ⟨p, .inr f⟩)) * rename (u p) f.1 - 1, Finset.univ.image fun f : {f // f ∈ P p.1} => X (.inr (.inl ⟨p, .inr f⟩)), by
        ext x; simp only [CP, Set.mem_ofPred_eq, Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff, map_sub, map_mul, aeval_X, map_one, ren, sub_eq_zero, forall_and]⟩
    have b2 : Basic {x : st → ℝ | (fun _ : Unit => x (.inr (.inr ()))) ∈ {z : Unit → ℝ | z () = κ₁}} := PT4.Equi.Basic.pull (PT4.Syd.pt_basic hκ) fun _ => (.inr (.inr ()) : st)
    exact PT4.Equi.Basic.inter b1 b2
  have pc : ∀ (p : G × G) (f : MvPolynomial (ν ⊕ (κ' p.1 ⊕ ν)) ℚ), Continuous fun x : st → ℝ => aeval (fun i => x (u p i)) f := fun p f => by
    have : (fun x : st → ℝ => aeval (fun i => x (u p i)) f) = fun x => eval x (map (algebraMap ℚ ℝ) (rename (u p) f)) := funext fun x => by rw [← ren, aeval_def, eval₂_eq_eval_map]
    rw [this]; exact continuous_eval _
  have Tc : IsClosed T := by
    have : T = (⋂ p : G × G, ({x | ∀ f : {f // f ∈ E p.1}, aeval (fun i => x (u p i)) f.1 = 0} ∩ {x | ∀ f : {f // f ∈ P p.1}, x (.inr (.inl ⟨p, .inr f⟩)) * aeval (fun i => x (u p i)) f.1 = 1 ∧ 0 ≤ x (.inr (.inl ⟨p, .inr f⟩))})) ∩ {x | x (.inr (.inr ())) = κ₁} := by
      ext x
      simp only [T, CE, CP, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      refine and_congr_left fun _ => forall_congr' fun p => and_congr_right fun _ => forall_congr' fun f => and_congr_right fun h => ⟨le_of_lt, fun q => lt_of_le_of_ne q fun h0 => ?_⟩
      rw [← h0, zero_mul] at h; exact zero_ne_one h
    rw [this]
    refine (isClosed_iInter fun p => IsClosed.inter ?_ ?_).inter (isClosed_eq (continuous_apply _) continuous_const)
    · simp only [Set.ofPred_forall]; exact isClosed_iInter fun f => isClosed_eq (pc p f.1) continuous_const
    · simp only [Set.ofPred_forall, Set.ofPred_and]
      exact isClosed_iInter fun f => (isClosed_eq ((continuous_apply _).mul (pc p f.1)) continuous_const).inter (isClosed_le continuous_const (continuous_apply _))
  -- the permutations
  let R : G → Equiv.Perm st := fun g => Equiv.sumCongr ((Equiv.mulRight g⁻¹).prodCongr (Equiv.refl ν)) (Equiv.sumCongr
    { toFun := fun q => ⟨(q.1.1, q.1.2 * g⁻¹), q.2⟩
      invFun := fun q => ⟨(q.1.1, q.1.2 * g), q.2⟩
      left_inv := fun ⟨⟨a, b⟩, q⟩ => by simp
      right_inv := fun ⟨⟨a, b⟩, q⟩ => by simp } (Equiv.refl Unit))
  let π : G →* Equiv.Perm st :=
    { toFun := R
      map_one' := Equiv.ext fun i => by
        rcases i with ⟨h, n⟩ | ⟨⟨g, h⟩, q⟩ | k
        · show (Sum.inl (h * (1 : G)⁻¹, n) : st) = Sum.inl (h, n); rw [inv_one, mul_one]
        · show (Sum.inr (Sum.inl ⟨(g, h * (1 : G)⁻¹), q⟩) : st) = Sum.inr (Sum.inl ⟨(g, h), q⟩); rw [inv_one, mul_one]
        · rfl
      map_mul' := fun a b => Equiv.ext fun i => by
        rcases i with ⟨h, n⟩ | ⟨⟨g, h⟩, q⟩ | k
        · show (Sum.inl (h * (a * b)⁻¹, n) : st) = Sum.inl (h * b⁻¹ * a⁻¹, n); rw [_root_.mul_inv_rev, mul_assoc]
        · show (Sum.inr (Sum.inl ⟨(g, h * (a * b)⁻¹), q⟩) : st) = Sum.inr (Sum.inl ⟨(g, h * b⁻¹ * a⁻¹), q⟩); rw [_root_.mul_inv_rev, mul_assoc]
        · rfl }
  have Rs : ∀ (g : G) (y : S) i, F (g • y) i = F y ((π g).symm i) := fun g y i => by
    rcases i with ⟨h, n⟩ | ⟨⟨a, h⟩, (k | f)⟩ | k
    · show (h • g • y : S).1 n = ((h * g⁻¹⁻¹) • y : S).1 n; rw [inv_inv, mul_smul]
    · show e a (h • g • y) k = e a ((h * g) • y) k; rw [mul_smul]
    · show (aeval (gr a (h • g • y)) f.1)⁻¹ = (aeval (gr a ((h * g) • y)) f.1)⁻¹; rw [mul_smul]
    · rfl
  have Fc : Continuous F := continuous_pi fun i => by
    rcases i with ⟨h, n⟩ | ⟨⟨g, h⟩, (k | f)⟩ | k
    · exact (continuous_apply n).comp (gc h)
    · exact (continuous_apply k).comp ((ec g).comp (continuous_induced_rng.2 (gc h)))
    · have h1 : Continuous fun y : S => aeval (gr g (h • y)) f.1 := by
        have : (fun y : S => aeval (gr g (h • y)) f.1) = fun y => eval (gr g (h • y)) (map (algebraMap ℚ ℝ) f.1) := funext fun y => by rw [aeval_def, eval₂_eq_eval_map]
        rw [this]
        refine (continuous_eval _).comp ?_
        have hh : Continuous fun y : S => h • y := continuous_induced_rng.2 (gc h)
        refine continuous_pi fun i => ?_
        rcases i with n | k | n
        · exact (continuous_apply n).comp (gc h)
        · exact (continuous_apply k).comp ((ec g).comp hh)
        · exact (continuous_apply n).comp ((gc g).comp hh)
      exact h1.inv₀ fun y => (((hgr g _).1 ⟨h • y, rfl⟩).2 f.1 f.2).ne'
    · exact continuous_const
  have F1 : ∀ y (n : ν), F y (.inl (1, n)) = y.1 n := fun y n => by show (1 • y : S).1 n = _; rw [one_smul]
  have im : ∀ x : T, (fun n => x.1 (.inl (1, n))) ∈ S := fun x => by
    obtain ⟨y, hy⟩ := (TF x.1).1 x.2
    have : (fun n => x.1 (.inl (1, n))) = y.1 := funext fun n => by rw [hy, F1]
    rw [this]; exact y.2
  let ι : S ≃ₜ T :=
    { toFun := fun y => ⟨F y, (TF _).2 ⟨y, rfl⟩⟩
      invFun := fun x => ⟨_, im x⟩
      left_inv := fun y => Subtype.ext (funext fun n => F1 y n)
      right_inv := fun x => Subtype.ext (by
        obtain ⟨y, hy⟩ := (TF x.1).1 x.2
        have : (⟨_, im x⟩ : S) = y := Subtype.ext (funext fun n => by show x.1 _ = _; rw [hy, F1])
        show F ⟨_, im x⟩ = x.1
        rw [this, hy])
      continuous_toFun := Fc.subtype_mk _
      continuous_invFun := Continuous.subtype_mk (f := fun x : T => fun n => x.1 (.inl (1, n))) (continuous_pi fun n => (continuous_apply (Sum.inl (1, n) : st)).comp continuous_subtype_val) _ }
  have fs : ∀ g (x : st → ℝ), x ∈ T → (fun i => x ((π g).symm i)) ∈ T := fun g x hx => by
    obtain ⟨y, rfl⟩ := (TF x).1 hx
    exact (TF _).2 ⟨g • y, funext fun i => (Rs g y i).symm⟩
  refine ⟨st, inferInstance, T, π, ι, Tb, Tc, fun g x => ⟨fs g x, fun h => ?_⟩, Rs, fun n => ⟨.inl (1, n), fun x => rfl⟩, .inr (.inr ()), fun x hx => hx.2⟩
  have := fs g⁻¹ _ h
  have e : (fun i => x ((π g).symm ((π g⁻¹).symm i))) = x := funext fun i => by rw [map_inv]; exact congrArg x ((π g).symm_apply_apply i)
  rwa [e] at this

/--
SOURCE. a finite group G acts on a non-empty basic set S by basic maps, κ₁ is a real algebraic number. There are a closed basic set Ŝ ⊂ R^n, an action of G on R^n by permutations of the coordinates that keeps Ŝ, and an equivariant homeomorphism ι : S → Ŝ whose inverse is regular, such that one coordinate has the constant value κ₁ on Ŝ.
HAND PROOF. For g in G let e_g be the further coordinates of the map y ↦ gy, and let {(y, e_g(y), gy)} be given by f_(g,i) = 0, h_(g,j) > 0. Let ι(y) be the list of all numbers (hy)_n (h in G), e_g(hy)_k, 1/h_(g,j)(hy, e_g(hy), ghy) (g, h in G) and κ₁. Its image T is given by the equations f_(g,i) = 0, z h_(g,j) = 1, by z > 0, and by μ(k) = 0 with rational bounds that isolate κ₁ among the zeros of its minimal polynomial μ. So T is basic, and it is closed since z ≠ 0 lets us write z ≥ 0 and since k = κ₁ is closed. That a point of T comes from S: for each pair (g,h) the point (y, e, w) read off T lies in the graph of g, so all entries are determined by y = the entry h = 1. The element a of G permutes the names of the coordinates by h ↦ ha⁻¹ (g, n, k, j and the last coordinate stay), and ι(ay) is the list ι(y) permuted in this way, since h(ay) = (ha)y. The inverse of ι reads the coordinates (1, n), so it is a projection.
FIDELITY. `Basic T` is a basic set over Q in R^n; `IsClosed T`; π : G → Perm(Fin n) is a homomorphism, g acts on R^n by (gx)_i = x_(π(g)⁻¹ i), and x is in T if and only if gx is; ι is a homeomorphism with ι(gy) = gι(y); each coordinate of ι⁻¹ is a regular function (it is even a coordinate); the last clause is the constant coordinate. S need not be non-empty here: this is more general. -/
theorem lem_model (hG : ∀ g : G, PT4.Equi.BasicMap (S := S) fun y => ((g • y : S) : ν → ℝ)) (κ₁ : ℝ) (hκ : IsAlgebraic ℚ κ₁) :
    ∃ (n : ℕ) (T : Set (Fin n → ℝ)) (π : G →* Equiv.Perm (Fin n)) (ι : S ≃ₜ T), Basic T ∧ IsClosed T ∧ (∀ (g : G) (x : Fin n → ℝ), x ∈ T ↔ (fun i => x ((π g).symm i)) ∈ T) ∧
      (∀ (g : G) (y : S) i, (ι (g • y)).1 i = (ι y).1 ((π g).symm i)) ∧ (∀ k : ν, Reg (Subtype.val : T → Fin n → ℝ) fun x => (ι.symm x).1 k) ∧ ∃ j, ∀ x ∈ T, x j = κ₁ := by
  obtain ⟨st, fst, T, π, ι, h1, h2, h3, h4, h5, j, h6⟩ := lem_model_types hG κ₁ hκ
  obtain ⟨n, ⟨q⟩⟩ := Finite.exists_equiv_fin st
  let c : (st → ℝ) ≃ₜ (Fin n → ℝ) := Homeomorph.piCongrLeft (Y := fun _ => ℝ) q
  have cv : ∀ x i, c x i = x (q.symm i) := fun x i => by
    obtain ⟨i, rfl⟩ := q.surjective i
    rw [q.symm_apply_apply]; exact Equiv.piCongrLeft_apply_apply (P := fun _ => ℝ) q x i
  have csv : ∀ x i, c.symm x i = x (q i) := fun x i => by
    have := cv (c.symm x) (q i); rw [c.apply_symm_apply, q.symm_apply_apply] at this; exact this.symm
  let T' : Set (Fin n → ℝ) := {x | (fun i => x (q i)) ∈ T}
  let k : T ≃ₜ T' := c.subtype fun x => by
    show _ ↔ (fun i => c x (q i)) ∈ T
    have : (fun i => c x (q i)) = x := funext fun i => by rw [cv, q.symm_apply_apply]
    rw [this]
  let P : Equiv.Perm st ≃* Equiv.Perm (Fin n) := q.permCongrHom
  have Ps : ∀ σ i, (P σ).symm i = q (σ.symm (q.symm i)) := fun σ i => rfl
  refine ⟨n, T', P.toMonoidHom.comp π, ι.trans k, PT4.Equi.Basic.pull h1 _, h2.preimage (continuous_pi fun i => continuous_apply _), fun g x => ?_, fun g y i => ?_, fun m => ?_, q j, fun x hx => h6 _ hx⟩
  · show (fun i => x (q i)) ∈ T ↔ (fun i => x ((P (π g)).symm (q i))) ∈ T
    rw [h3 g]
    simp only [Ps, q.symm_apply_apply]
  · show c (ι (g • y)).1 i = c (ι y).1 ((P (π g)).symm i)
    rw [cv, cv, h4, Ps, q.symm_apply_apply]
  · obtain ⟨i, hi⟩ := h5 m
    refine ⟨X (q i), 1, fun x => ⟨by simp, ?_⟩⟩
    show (ι.symm (k.symm x)).1 m = _
    rw [hi]
    simp only [aeval_X, map_one, div_one]
    exact csv x.1 i

end

end PL.N1
