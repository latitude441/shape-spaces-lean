/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.GroupWithMarkedFaces.Names
public import Library.GroupWithMarkedFaces.Frame
public import Library.FacesNoSymmetry.GoodTables

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: a part of the proof of Lemma 3.3. Written from the Lean proof.

inv_low. Let r1 be a positive regular function. Put r(y) = 1/(the sum over g in G of 1/r1(gy)). It is positive and regular, G permutes the terms, and the term for g = 1 shows r <= r1.
tau_val and tau_ker. The form t_l is the difference of two multiples of the facet forms at the two ends that do not contain l, with the factors that make the values -1 and 1. A vector at which the D common forms are 0 lies in the plane of the two ends. The form s is 1 at both ends, and t_l is -1 and 1, so the vector is 0 if s and t_l are 0 there also.
turn. If g takes the first end of l to the second end, it takes the edge to an edge at the second end with the same name. So gl = l, and g exchanges the ends and keeps each common facet.
cutG_sh and capJ_sh. If the two ends of gl are the images of the ends of l in their order, the slope and t are both kept. If they are exchanged, both change the sign. So the product of slope and t is kept, and also the cutting form.

=== STATEMENTS
* inv_low : Below each positive regular function on S there is a positive regular function that G does not change.
* tau_ker : Only the zero vector is 0 on the D common facet forms of an edge, on s and on t_l.
* cutG_sh : The isometry g takes the cutting forms for the point y to the cutting forms for the point gy.
* capJ_sh : The isometry g takes the cap forms for the point y to the cap forms for the point gy.
-/

/-! # Group with marked faces: depth

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Gf

export PT4.Pa (iv)

open PT4.Dm PT4.Jc PT4.Syd PT4.Fp

open PT4.Fa (Reg.one Reg.zero Reg.dot Reg.inv Reg.iv fam_low)

section

variable {st : Type} {E0 H0 : Finset (MvPolynomial st ℚ)} {G : Type} [Group G] [Fintype G] [MulAction G (Basic E0 H0)] (ar : ∀ (g : G) i, Reg E0 H0 fun y => (g • y).1 i)

include ar

/-- a positive regular function has an invariant positive regular function below it -/
theorem inv_low {r1 : Basic E0 H0 → ℝ} (rr : Reg E0 H0 r1) (r0 : ∀ y, 0 < r1 y) : ∃ r : Basic E0 H0 → ℝ, Reg E0 H0 r ∧ (∀ y, 0 < r y ∧ r y ≤ r1 y) ∧ ∀ (g : G) y, r (g • y) = r y := by
  have p : ∀ (y : Basic E0 H0) (g : G), 0 < (r1 (g • y))⁻¹ := fun y g => inv_pos.2 (r0 _)
  have sp : ∀ y : Basic E0 H0, 0 < ∑ g : G, (r1 (g • y))⁻¹ := fun y => Finset.sum_pos (fun g _ => p y g) ⟨1, Finset.mem_univ _⟩
  refine ⟨fun y => (∑ g : G, (r1 (g • y))⁻¹)⁻¹, Reg.inv (Reg.sum _ fun g => Reg.inv (reg_comp rr (ar g)) fun y => (r0 _).ne') fun y => (sp y).ne', fun y => ⟨inv_pos.2 (sp y), ?_⟩, fun g y => ?_⟩
  · refine inv_le_of_inv_le₀ (r0 y) ?_
    have := Finset.single_le_sum (f := fun g : G => (r1 (g • y))⁻¹) (fun g _ => (p y g).le) (Finset.mem_univ 1)
    simpa only [one_smul] using this
  · show (∑ h : G, (r1 (h • g • y))⁻¹)⁻¹ = _
    congr 1
    exact Fintype.sum_equiv (Equiv.mulRight g) _ _ fun h => by rw [Equiv.coe_mulRight, mul_smul]

end

section

variable {D : ℕ} {G N L B : Type} {J : G → Type} [Fintype G] [Fintype N] [Fintype L] [Fintype B] [∀ v, Fintype (J v)] {C : CombJ D G N L B J}

variable {H : N → EV (D + 2)} {s : EV (D + 2)} {u : G → EV (D + 2)} {f : B → EV (D + 2)}

theorem smJ_mono (R : RlzJ C H s u f) {e e1 : ℝ} (S : SmJ C H s f e1) (e0 : 0 < e) (h : e ≤ e1) : SmJ C H s f e := by
  refine ⟨e0, fun v y y0 hm hc => ?_, fun l b => ?_, fun l y hy n h1 h2 => ?_⟩
  · have p : 0 ≤ ∑ m, H (C.Hv v m) ⬝ᵥ y := Finset.sum_nonneg fun m _ => hm m
    rw [capJ_dot] at hc
    have s0 : 0 ≤ s ⬝ᵥ y := by
      by_contra q; push Not at q
      have := mul_neg_of_pos_of_neg (show 0 < 40 * e by linarith) q; linarith
    have hc' : capJ C H s e1 v ⬝ᵥ y ≤ 0 := by rw [capJ_dot]; have := mul_le_mul_of_nonneg_right h s0; linarith
    obtain ⟨a1, a2, a3⟩ := S.nc v y y0 hm hc'
    exact ⟨a1, a2, fun n hn => by have := a3 n hn; have := mul_le_mul_of_nonneg_right h s0; linarith⟩
  · have := S.nb l b; linarith
  · have := S.ne l y hy n h1 h2
    have s0 : 0 ≤ s ⬝ᵥ y := by
      by_cases q : y = 0
      · rw [q, dotProduct_zero]
      · exact (R.s_pos hy q).le
    have := mul_le_mul_of_nonneg_right h s0; linarith

/-- a bound for a form on the cone -/
noncomputable def Bf (u : G → EV (D + 2)) (f : B → EV (D + 2)) (t : EV (D + 2)) : ℝ := 1 + (∑ v, (t ⬝ᵥ u v) * (t ⬝ᵥ u v) + ∑ b, (t ⬝ᵥ f b) * (t ⬝ᵥ f b))

theorem Bf_pos (t : EV (D + 2)) : 0 < Bf u f t := by
  have := Finset.sum_nonneg fun v (_ : v ∈ Finset.univ) => mul_self_nonneg (t ⬝ᵥ u v)
  have := Finset.sum_nonneg fun v (_ : v ∈ Finset.univ) => mul_self_nonneg (t ⬝ᵥ f v)
  unfold Bf; linarith

theorem Bf_bd (R : RlzJ C H s u f) (t : EV (D + 2)) {y : EV (D + 2)} (hy : ∀ n, 0 ≤ H n ⬝ᵥ y) : |t ⬝ᵥ y| ≤ Bf u f t * (s ⬝ᵥ y) := by
  obtain ⟨c, d, c0, d0, e⟩ := R.comp y hy
  have v1 := PT4.Dm.Rlz.val e t
  have v2 := PT4.Dm.Rlz.val e s
  simp only [R.us, R.fs, mul_one] at v2
  have ab : ∀ a : ℝ, |a| ≤ 1 + a * a := fun a => by rcases abs_cases a with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith [sq_nonneg (a - 1), sq_nonneg (a + 1)]
  have n1 := fun v => mul_self_nonneg (t ⬝ᵥ u v)
  have n2 := fun v => mul_self_nonneg (t ⬝ᵥ f v)
  have s1 := Finset.sum_nonneg fun v (_ : v ∈ Finset.univ) => n1 v
  have s2 := Finset.sum_nonneg fun v (_ : v ∈ Finset.univ) => n2 v
  have b1 : ∀ v, |t ⬝ᵥ u v| ≤ Bf u f t := fun v => by
    have := Finset.single_le_sum (f := fun v => (t ⬝ᵥ u v) * (t ⬝ᵥ u v)) (fun v _ => n1 v) (Finset.mem_univ v)
    have := ab (t ⬝ᵥ u v); unfold Bf; linarith
  have b2 : ∀ v, |t ⬝ᵥ f v| ≤ Bf u f t := fun v => by
    have := Finset.single_le_sum (f := fun v => (t ⬝ᵥ f v) * (t ⬝ᵥ f v)) (fun v _ => n2 v) (Finset.mem_univ v)
    have := ab (t ⬝ᵥ f v); unfold Bf; linarith
  rw [v1, v2]
  calc _ ≤ |∑ v, c v * (t ⬝ᵥ u v)| + |∑ b, d b * (t ⬝ᵥ f b)| := abs_add_le _ _
    _ ≤ ∑ v, c v * Bf u f t + ∑ b, d b * Bf u f t := add_le_add
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => by rw [abs_mul, abs_of_nonneg (c0 v)]; exact mul_le_mul_of_nonneg_left (b1 v) (c0 v)))
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => by rw [abs_mul, abs_of_nonneg (d0 v)]; exact mul_le_mul_of_nonneg_left (b2 v) (d0 v)))
    _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_mul]; ring

open Classical in
/-- the facet at the corner v that does not contain the edge l -/
noncomputable def opF (C : CombJ D G N L B J) (v : G) (l : L) : N := if h : ∃ a, C.ed v a = l then C.Hv v (C.ax v h.choose) else C.Hv v 0

theorem opF_ed (v : G) (a : J v) : opF C v (C.ed v a) = C.Hv v (C.ax v a) := by
  have h : ∃ a', C.ed v a' = C.ed v a := ⟨a, rfl⟩
  unfold opF; rw [dite_eq_left h, C.ei v h.choose_spec]

/-- the form of the edge that is 0 at the end v and 1 at the end w -/
noncomputable def alF (C : CombJ D G N L B J) (H : N → EV (D + 2)) (u : G → EV (D + 2)) (v w : G) (l : L) : EV (D + 2) := (H (opF C v l) ⬝ᵥ u w)⁻¹ • H (opF C v l)

/-- the form of the edge that is -1 at the first end and 1 at the second end -/
noncomputable def tauF (C : CombJ D G N L B J) (H : N → EV (D + 2)) (u : G → EV (D + 2)) (l : L) : EV (D + 2) := alF C H u (C.e0 l) (C.e1 l) l - alF C H u (C.e1 l) (C.e0 l) l

theorem tri_m (v : G) (l : L) (h : ∃ a, C.ed v a = l) (i) : ∃ m, C.Hv v m = C.tri l i := by obtain ⟨a, rfl⟩ := h; exact ⟨_, C.qt v a i⟩

theorem op_pos (R : RlzJ C H s u f) {v w : G} {l : L} (h1 : ∃ a, C.ed v a = l) (h2 : ∃ a, C.ed w a = l) (hv : v ≠ w) : H (opF C v l) ⬝ᵥ u v = 0 ∧ 0 < H (opF C v l) ⬝ᵥ u w := by
  obtain ⟨a, rfl⟩ := h1
  rw [opF_ed]
  refine ⟨(R.un _ _).2.2 ⟨_, rfl⟩, lt_of_le_of_ne (R.un _ _).1 fun q => hv (C.inj v w fun m => ?_)⟩
  rcases (C.qp v).cases a m with rfl | ⟨i, rfl⟩
  · exact (R.un _ _).2.1 q.symm
  · rw [C.qt]; exact tri_m w _ h2 i

theorem tau_val (R : RlzJ C H s u f) (l : L) : tauF C H u l ⬝ᵥ u (C.e0 l) = -1 ∧ tauF C H u l ⬝ᵥ u (C.e1 l) = 1 := by
  obtain ⟨a1, a2⟩ := op_pos R (C.at0 l) (C.at1 l) (C.ne l)
  obtain ⟨b1, b2⟩ := op_pos R (C.at1 l) (C.at0 l) (C.ne l).symm
  constructor <;> simp only [tauF, alF, sub_dotProduct, smul_dotProduct, smul_eq_mul, a1, b1, mul_zero, zero_sub, sub_zero, inv_mul_cancel₀ a2.ne', inv_mul_cancel₀ b2.ne']

/-- the forms of an edge with s and tau see everything -/
theorem tau_ker (R : RlzJ C H s u f) (l : L) {z : EV (D + 2)} (h1 : ∀ i, H (C.tri l i) ⬝ᵥ z = 0) (h2 : s ⬝ᵥ z = 0) (h3 : tauF C H u l ⬝ᵥ z = 0) : z = 0 := by
  obtain ⟨a, ha⟩ := C.at0 l
  obtain ⟨-, p⟩ := op_pos R (C.at0 l) (C.at1 l) (C.ne l)
  obtain ⟨t, ht⟩ := R.uk (C.e0 l) (z - (H (opF C (C.e0 l) l) ⬝ᵥ z / H (opF C (C.e0 l) l) ⬝ᵥ u (C.e1 l)) • u (C.e1 l)) fun m => by
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    rcases (C.qp (C.e0 l)).cases a m with rfl | ⟨i, rfl⟩
    · have e := opF_ed (C := C) (C.e0 l) a
      rw [ha] at e; rw [← e, div_mul_cancel₀ _ p.ne', sub_self]
    · rw [C.qt, ha, h1, (R.un _ _).2.2 (tri_m _ _ (C.at1 l) i), mul_zero, sub_zero]
  obtain ⟨α, hα⟩ : ∃ α, α = H (opF C (C.e0 l) l) ⬝ᵥ z / H (opF C (C.e0 l) l) ⬝ᵥ u (C.e1 l) := ⟨_, rfl⟩
  rw [← hα] at ht
  have e : z = t • u (C.e0 l) + α • u (C.e1 l) := by rw [← ht, sub_add_cancel]
  rw [e, dotProduct_add, dotProduct_smul, dotProduct_smul, R.us, R.us] at h2
  rw [e, dotProduct_add, dotProduct_smul, dotProduct_smul, (tau_val R l).1, (tau_val R l).2] at h3
  simp only [smul_eq_mul, mul_one, mul_neg] at h2 h3
  rw [e, show t = 0 by linarith, show α = 0 by linarith]; simp

theorem cutG_e {μ : Type} [Fintype μ] (Tb : L → (Fin 3 ⊕ μ) → Fin D → ℝ) (th : L → EV (D + 2)) (e : ℝ) (w : L → (Fin 3 ⊕ μ) → ℝ) (v : G) (a : J v) (r) :
    cutG C Tb H s th e w (rrJ C v (.inr (a, r))) = EcG (Tb (C.ed v a)) e (w (C.ed v a)) (fun i => H (C.tri (C.ed v a) i)) s (th (C.ed v a)) r := rfl

theorem cutG_m {μ : Type} [Fintype μ] (Tb : L → (Fin 3 ⊕ μ) → Fin D → ℝ) (th : L → EV (D + 2)) (e : ℝ) (w : L → (Fin 3 ⊕ μ) → ℝ) (v : G) (m) :
    cutG C Tb H s th e w (rrJ C v (.inl m)) = H (C.Hv v m) := rfl

end

section

variable {D : ℕ} {G Q N L B Y ν : Type} [Group G] [Fintype G] [Fintype Q] [Fintype N] [Fintype L] [Fintype B] [MulAction G N] [MulAction G L] [MulAction G B] [MulAction G Y] {J : Q → Type} [∀ q, Fintype (J q)] {C : CombJ D (G × Q) N L B fun v => J v.2}

/-- the names are equivariant -/
structure GNam (C : CombJ D (G × Q) N L B fun v => J v.2) : Prop where
  g1 : ∀ (g : G) v m, C.Hv (sh g v) m = g • C.Hv v m
  g2 : ∀ (g : G) (v : G × Q) (j : J v.2), C.ed (sh g v) j = g • C.ed v j
  g3 : ∀ (g : G) (l : L) i, C.tri (g • l) i = g • C.tri l i
  orb : ∀ (g : G) (v : G × Q) (a b : J v.2), g • C.ed v a = C.ed v b → a = b
  col : ∀ (g : G) (v : G × Q) m m', g • C.Hv v m = C.Hv v m' → m = m'

/-- the base family is equivariant -/
structure GEq (T : G → EV (D + 2) ≃ₗ[ℝ] EV (D + 2)) (H : Y → N → EV (D + 2)) (s : EV (D + 2)) (u : Y → G × Q → EV (D + 2)) (f : Y → B → EV (D + 2)) : Prop where
  hH : ∀ g y n z, H (g • y) (g • n) ⬝ᵥ T g z = H y n ⬝ᵥ z
  hs : ∀ g z, s ⬝ᵥ T g z = s ⬝ᵥ z
  hu : ∀ (g : G) y v, u (g • y) (sh g v) = T g (u y v)
  hf : ∀ (g : G) y b, f (g • y) (g • b) = T g (f y b)

variable (S : GNam C)

include S

theorem ends (g : G) (l : L) : (C.e0 (g • l) = sh g (C.e0 l) ∧ C.e1 (g • l) = sh g (C.e1 l)) ∨ (C.e0 (g • l) = sh g (C.e1 l) ∧ C.e1 (g • l) = sh g (C.e0 l)) := by
  have key : ∀ v, (∃ a, C.ed v a = l) → sh g v = C.e0 (g • l) ∨ sh g v = C.e1 (g • l) := fun v h => C.only _ _ fun i => by
    obtain ⟨m, hm⟩ := tri_m (C := C) v l h i
    exact ⟨m, by rw [S.g1, S.g3, hm]⟩
  have ne : sh g (C.e0 l) ≠ sh g (C.e1 l) := fun h => C.ne l (sh_inj g h)
  rcases key _ (C.at0 l) with a | a <;> rcases key _ (C.at1 l) with b | b
  · exact absurd (a.trans b.symm) ne
  · exact .inl ⟨a.symm, b.symm⟩
  · exact .inr ⟨b.symm, a.symm⟩
  · exact absurd (a.trans b.symm) ne

/-- an element that carries the first end of an edge to the second end turns the edge -/
theorem turn {g : G} {l : L} (h : sh g (C.e0 l) = C.e1 l) : g • l = l ∧ sh g (C.e1 l) = C.e0 l ∧ ∀ i, g • C.tri l i = C.tri l i := by
  have t3 : ∀ i, g • C.tri l i = C.tri l i := fun i => by
    obtain ⟨m, hm⟩ := tri_m (C := C) (C.e0 l) l (C.at0 l) i
    obtain ⟨m', hm'⟩ := tri_m (C := C) (C.e1 l) l (C.at1 l) i
    have h1 : g • C.tri l i = C.Hv (C.e1 l) m := by rw [← hm, ← S.g1, h]
    have h2 := S.col g (C.e1 l) m' m (by rw [hm', h1])
    rw [h1, ← h2, hm']
  have t2 : sh g (C.e1 l) = C.e0 l := by
    refine (C.only l _ fun i => ?_).resolve_right fun e => C.ne l (sh_inj g (h.trans e.symm))
    obtain ⟨m', hm'⟩ := tri_m (C := C) (C.e1 l) l (C.at1 l) i
    exact ⟨m', by rw [S.g1, hm', t3]⟩
  obtain ⟨a, ha⟩ := C.at0 l
  have mv : ∀ v w : G × Q, v = w → (∃ b, C.ed v b = g • l) → ∃ b, C.ed w b = g • l := by rintro v _ rfl h; exact h
  obtain ⟨b, hb⟩ : ∃ b, C.ed (C.e0 l) b = g • l := by
    rcases ends S g l with ⟨k1, k2⟩ | ⟨k1, k2⟩
    · exact mv _ _ (k2.trans t2) (C.at1 (g • l))
    · exact mv _ _ (k1.trans t2) (C.at0 (g • l))
  have := S.orb g (C.e0 l) a b (by rw [ha, hb])
  exact ⟨by rw [← hb, ← this, ha], t2, t3⟩

theorem ax_sh (g : G) (v : G × Q) (a : J v.2) : C.ax (sh g v) a = C.ax v a := by
  rcases (C.qp (sh g v)).cases a (C.ax v a) with h | ⟨i, h⟩
  · exact h.symm
  · exfalso
    have h1 := C.qt (sh g v) a i
    rw [h, S.g1, S.g2, S.g3, ← C.qt v a i] at h1
    exact (C.qp v).ne a i (C.hv v (MulAction.injective g h1)).symm

theorem opF_sh (g : G) (v : G × Q) (l : L) (h : ∃ a, C.ed v a = l) : opF C (sh g v) (g • l) = g • opF C v l := by
  obtain ⟨a, rfl⟩ := h
  rw [← S.g2 g v a, opF_ed (C := C) (sh g v) a, opF_ed, S.g1, ax_sh S]

variable {T : G → EV (D + 2) ≃ₗ[ℝ] EV (D + 2)} {H : Y → N → EV (D + 2)} {s : EV (D + 2)} {u : Y → G × Q → EV (D + 2)} {f : Y → B → EV (D + 2)} (E : GEq T H s u f)

include E

theorem alF_sh (g : G) (y : Y) (v w : G × Q) (l : L) (h : ∃ a, C.ed v a = l) (z) : alF C (H (g • y)) (u (g • y)) (sh g v) (sh g w) (g • l) ⬝ᵥ T g z = alF C (H y) (u y) v w l ⬝ᵥ z := by
  unfold alF
  rw [opF_sh S g v l h, smul_dotProduct, smul_dotProduct, E.hH, E.hu, E.hH]

theorem tauF_sh (g : G) (y : Y) (l : L) (z) : (C.e0 (g • l) = sh g (C.e0 l) ∧ C.e1 (g • l) = sh g (C.e1 l) ∧ tauF C (H (g • y)) (u (g • y)) (g • l) ⬝ᵥ T g z = tauF C (H y) (u y) l ⬝ᵥ z) ∨
    (C.e0 (g • l) = sh g (C.e1 l) ∧ C.e1 (g • l) = sh g (C.e0 l) ∧ tauF C (H (g • y)) (u (g • y)) (g • l) ⬝ᵥ T g z = -(tauF C (H y) (u y) l ⬝ᵥ z)) := by
  rcases ends S g l with ⟨a, b⟩ | ⟨a, b⟩
  · refine .inl ⟨a, b, ?_⟩
    unfold tauF; rw [a, b, sub_dotProduct, sub_dotProduct, alF_sh S E g y _ _ l (C.at0 l), alF_sh S E g y _ _ l (C.at1 l)]
  · refine .inr ⟨a, b, ?_⟩
    unfold tauF; rw [a, b, sub_dotProduct, sub_dotProduct, alF_sh S E g y _ _ l (C.at0 l), alF_sh S E g y _ _ l (C.at1 l)]; ring

/-- the slope form is equivariant: both factors change their sign when the ends change their places -/
theorem slT_sh (ze : Y → ν → ℝ) (g : G) (y : Y) (l : L) (r) (z) : slo ze (g • y) (C.e0 (g • l)) (C.e1 (g • l)) r * (tauF C (H (g • y)) (u (g • y)) (g • l) ⬝ᵥ T g z) = slo ze y (C.e0 l) (C.e1 l) r * (tauF C (H y) (u y) l ⬝ᵥ z) := by
  rcases tauF_sh S E g y l z with ⟨a, b, c⟩ | ⟨a, b, c⟩
  · rw [a, b, c, slo_sh]
  · rw [a, b, c, slo_sh, slo_neg]; ring

/-- g carries the forms for y to the forms for g y -/
theorem cutG_sh [Fintype ν] {ze : Y → ν → ℝ} {Tb : L → (Fin 3 ⊕ Mu ν) → Fin D → ℝ} (hT : ∀ (g : G) l, Tb (g • l) = Tb l) {e c : Y → ℝ} (ei : ∀ (g : G) y, e (g • y) = e y) (ci : ∀ (g : G) y, c (g • y) = c y) (g : G) (y : Y) (v) (i) (z) :
    cutG C Tb (H (g • y)) s (tauF C (H (g • y)) (u (g • y))) (e (g • y)) (fun l r => c (g • y) * slo ze (g • y) (C.e0 l) (C.e1 l) r) (rrJ C (sh g v) i) ⬝ᵥ T g z =
      cutG C Tb (H y) s (tauF C (H y) (u y)) (e y) (fun l r => c y * slo ze y (C.e0 l) (C.e1 l) r) (rrJ C v i) ⬝ᵥ z := by
  rcases i with m | ⟨a, r⟩
  · refine Eq.trans ?_ (congrArg (· ⬝ᵥ z) (cutG_m (C := C) (H := H y) Tb _ _ _ v m).symm)
    rw [cutG_m, S.g1, E.hH]
  · refine Eq.trans ?_ (congrArg (· ⬝ᵥ z) (cutG_e (C := C) (H := H y) Tb _ _ _ v a r).symm)
    have e1 : C.ed (sh g v) a = g • C.ed v a := S.g2 g v a
    rw [cutG_e, EcG_dot, EcG_dot, e1, E.hs, hT, ei]
    simp only [S.g3, E.hH, mul_assoc]
    rw [slT_sh S E ze g y, ci]

theorem capJ_sh {e : Y → ℝ} (ei : ∀ (g : G) y, e (g • y) = e y) (g : G) (y : Y) (v) (z) : capJ C (H (g • y)) s (e (g • y)) (sh g v) ⬝ᵥ T g z = capJ C (H y) s (e y) v ⬝ᵥ z := by
  rw [capJ_dot, capJ_dot, E.hs, ei]; simp only [S.g1, E.hH]

end

end PT4.Gf
