/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.GroupWithMarkedFaces.BaseTable

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Lemma 3.2. Written from the Lean proof.

base_star. The inequalities of the shear are the hypotheses of the theorem on the sum with blocks at many vertices. So there is a polytope for each point of S, with the expected table.
base_top. The number of the facets at the special corners, the connected graph and the action of the group are read off from the table. A vertex that is not special is in a block, and it is determined there by the facets with a special corner. The isometry g takes the vertex w of the block at (h, q0) for the point y to the vertex w of the block at (gh, q0) for the point gy, because the block at (h, q0) is the block for the image of y under the inverse of h, in the frame W_h.
nf_edge. Let h take a special corner c to a neighbour. All facets at c but one contain hc. If c is an old corner, then h takes it to its neighbour in the coloured polytope. If c is in the block at (g, q0), then hc is in another block, so the D common facets are facets of the coloured polytope. They are at (g, q0) and at (hg, q0), so these two corners are neighbours. In both cases h turns an edge of the coloured polytope. So h is a reflection, and no reflection in G fixes a point of S.

=== STATEMENTS
* base_top : The coloured polytope with the blocks at the corners (g, q0) is an open family over S with an action of G as the assembly theorem needs it. In particular an element that takes a special corner to a neighbour fixes no point of S.
* base_star : For each point of S the coloured polytope with the sheared blocks at the corners (g, q0) is a polytope with the expected table of zeros.
* nf_edge : An element of G that takes a special corner to a neighbour fixes no point of S.
-/

/-! # Group with marked faces: base family

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Gf

export PT4.Pa (iv)

open PT4.Dm PT4.Fp PT4.Jc PT4.Dd PT4.Dma PT4.Syd

open PT4.Pa (iv_mul mul_iv)

open PT4.Fa (Reg.one Reg.zero Reg.dot Reg.inv Reg.iv)

section

variable {D : ℕ} {N G Q K A G0 st : Type} [Group G] [MulAction G N] [Fintype N] [Fintype G] [Fintype Q] [Fintype K] [Fintype A] [Fintype G0]
  {X : SCmb D N (G × Q)} {H : N → EV (D + 2)} {u : G × Q → EV (D + 2)} {T : G → EV (D + 2) ≃ₗ[ℝ] EV (D + 2)} {q0 : Q} {E0 H0 : Finset (MvPolynomial st ℚ)} [MulAction G (Basic E0 H0)]
  {F : G → Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ}

/-- the vertices of the base family -/
def tX (u : G × Q → EV (D + 2)) (q0 : Q) (F : G → Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ) (xc : Basic E0 H0 → Option (A ⊕ G0) → EV (D + 2)) (y : Basic E0 H0) : Orb G A ⊕ (G × Qn Q q0 G0) → EV (D + 2)
  | .inl p => bK F xc y p.1 (some (.inl p.2))
  | .inr (g, .inl q) => u (g, q.1)
  | .inr (g, .inr a) => bK F xc y g (some (.inr a))

/-- its forms -/
noncomputable def tL (H : N → EV (D + 2)) (F : G → Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ) (lc : Basic E0 H0 → Fin (D + 1) ⊕ K → EV (D + 2)) (y : Basic E0 H0) : N ⊕ Orb G K → EV (D + 2)
  | .inl n => H n
  | .inr p => cK F lc y p.1 (.inr p.2)

def tE : Orb G A ⊕ (G × Qn Q q0 G0) ≃ (G × {q // q ≠ q0}) ⊕ G × (A ⊕ G0) where
  toFun | .inl p => .inr (p.1, .inl p.2) | .inr (g, .inl q) => .inl (g, q) | .inr (g, .inr a) => .inr (g, .inr a)
  invFun | .inl (g, q) => .inr (g, .inl q) | .inr (g, .inl a) => .inl (g, a) | .inr (g, .inr a) => .inr (g, .inr a)
  left_inv := by rintro (⟨g, a⟩ | ⟨g, q | a⟩) <;> rfl
  right_inv := by rintro (⟨g, q⟩ | ⟨g, a | a⟩) <;> rfl

open Classical in
noncomputable def tG (q0 : Q) : G ⊕ G × {q // q ≠ q0} ≃ G × Q where
  toFun := Sum.elim (fun g => (g, q0)) fun p => (p.1, p.2.1)
  invFun v := if h : v.2 = q0 then .inl v.1 else .inr (v.1, ⟨v.2, h⟩)
  left_inv := by
    rintro (g | ⟨g, q⟩)
    · exact dif_pos rfl
    · exact dif_neg q.2
  right_inv v := by
    by_cases h : v.2 = q0
    · simp only [dif_pos h, Sum.elim_inl]; exact Prod.ext rfl h.symm
    · simp only [dif_neg h, Sum.elim_inr]

variable {xc : Basic E0 H0 → Option (A ⊕ G0) → EV (D + 2)} {lc : Basic E0 H0 → Fin (D + 1) ⊕ K → EV (D + 2)} {W : Fin (D + 1) ⊕ K → A ⊕ G0 → Prop}

theorem cb (R : Frm X H u T q0 F) (y : Basic E0 H0) (g : G) (f o) : cK F lc y g f ⬝ᵥ bK F xc y g o = lc (g⁻¹ • y) f ⬝ᵥ xc (g⁻¹ • y) o := iv_dot' (R.d g) _ _

theorem ck_h (R : Frm X H u T q0 F) (C : CF (-1) xc lc W) (y : Basic E0 H0) (g : G) (j) : cK F lc y g (.inl j) = H (X.c (g, q0) j) := by
  refine dotProduct_eq _ _ fun z => ?_
  show (lc (g⁻¹ • y) (.inl j) ᵥ* iv (F g)) ⬝ᵥ z = _
  rw [(C.cor _).lh, iv_dot, ← R.w2 g j, iv_app R]

/-- the hypotheses of the sum at many vertices -/
theorem base_star [Nontrivial Q] (hD : 1 ≤ D) (SR : SRl X H (Pi.single 0 1) u) (R : Frm X H u T q0 F) (C : CF (-1) xc lc W)
    (k1 : ∀ y g k v, v ≠ (g, q0) → 0 < cK F lc y g (.inr k) ⬝ᵥ u v) (k2 : ∀ y g g' k v, g' ≠ g → 0 < cK F lc y g (.inr k) ⬝ᵥ bK F xc y g' (some v))
    (l1 : ∀ y g f v, (∀ j, X.c (g, q0) j ≠ f) → 0 < H f ⬝ᵥ bK F xc y g (some v)) (y : Basic E0 H0) :
    StarD (x0K u q0) H (bK F xc y) (cK F lc y) fun g j => X.c (g, q0) j := by
  have nt : Nontrivial (Fin (D + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
  refine ⟨?_, fun g => pol_tr (C.cor _).pol (R.d g), fun g f => (SR.un f _).2, ck_h R C y, fun g => ?_, fun g k => ?_, fun g k v => k1 y g k _ fun h => v.2.2 (congrArg Prod.snd h), k2 y, l1 y, fun g j => ?_, fun g j => ?_, ⟨0⟩, ⟨1⟩, ?_⟩
  · have := pol_rn (scmb_pol SR) (tG (G := G) q0) (Equiv.refl N)
    have e : (fun i => u (tG q0 i)) = x0K u q0 := funext fun i => by rcases i with g | p <;> rfl
    rw [e] at this; exact this
  · show F g *ᵥ xc (g⁻¹ • y) none = _
    rw [(C.cor _).v0, Matrix.mulVec_smul, R.w3, neg_smul, one_smul]; rfl
  · rw [cb R]; exact (C.cor _).k0 k
  · obtain ⟨i, hi⟩ := exists_ne j
    refine ⟨(tG q0).symm (X.fl (g, q0) i), fun h => X.fne (g, q0) i ?_, ?_⟩
    · rw [Equiv.symm_apply_eq] at h; exact h
    · have e : x0K u q0 ((tG q0).symm (X.fl (g, q0) i)) = u (X.fl (g, q0) i) := by
        have : ∀ i, x0K u q0 i = u (tG q0 i) := fun i => by rcases i with g | p <;> rfl
        rw [this, Equiv.apply_symm_apply]
      rw [e]; exact (SR.un _ _).2.2 ⟨j, X.f1 _ i j hi.symm⟩
  · obtain ⟨v, hv⟩ := (C.cor (g⁻¹ • y)).exh hD j
    exact ⟨v, by rw [cb R, (C.cor _).lh]; exact hv⟩
  · obtain ⟨q, hq⟩ := exists_ne q0; exact ⟨(1, ⟨q, hq⟩)⟩

/-- the forms of a special corner that a group element keeps up to one: the element turns an edge of the coloured polytope -/
theorem nf_edge (hD : 1 ≤ D) (C : CF (-1) xc lc W) (y0 : Basic E0 H0) (cc : ∀ g v i, X.c (sh g v) i = g • X.c v i) {h : G} {v : G × Qn Q q0 G0} (e : Edg (tZ X q0 W) v (sh h v))
    (ef : ∃ f1, tZ X q0 W f1 (.inr v) ∧ ¬ tZ X q0 W f1 (.inr (sh h v)) ∧ ∀ f, tZ X q0 W f (.inr v) → f ≠ f1 → tZ X q0 W f (.inr (sh h v))) : ∃ v' i, sh h v' = X.fl v' i := by
  classical
  have h1 : h ≠ 1 := fun q => e.1 (by rw [q, show sh (1 : G) v = v from Prod.ext (one_mul _) rfl])
  have fin : ∀ (v' : G × Q) i, (∀ j, j ≠ i → X.c (sh h v') j = X.c v' j) → ∃ v' i, sh h v' = X.fl v' i := fun v' i k => by
    rcases X.f3 v' _ i k with q | q
    · exact absurd (sh_free q) h1
    · exact ⟨v', i, q⟩
  obtain ⟨f1, a1, a2, a3⟩ := ef
  obtain ⟨g, q | a⟩ := v
  · rcases f1 with n | p
    · obtain ⟨i, rfl⟩ := a1
      refine fin (g, q.1) i fun j hj => ?_
      obtain ⟨j', h'⟩ : ∃ j', X.c (h * g, q.1) j' = X.c (g, q.1) j := a3 (.inl (X.c (g, q.1) j)) ⟨j, rfl⟩ fun k => hj (c_in X _ (Sum.inl.inj k))
      have := X.lj h'; subst this; exact h'
    · exact a1.elim
  · have hg : h * g ≠ g := fun k => h1 (mul_eq_right.1 k)
    obtain ⟨k, hk⟩ : ∃ k, W (.inr k) (.inr a) := by
      obtain ⟨k, hk⟩ := (C.cor y0).exk (.inr a); exact ⟨k, (C.tab _ _ _).1 hk⟩
    have nk : ∀ k, ¬ tZ X q0 W (.inr (g, k)) (.inr (sh h (g, (.inr a : Qn Q q0 G0)))) := fun k q => hg q.1
    have uk : ∀ k', W (.inr k') (.inr a) → f1 = .inr (g, k') := fun k' hk' => by by_contra q; exact nk k' (a3 _ ⟨rfl, hk'⟩ (Ne.symm q))
    have f1k := uk k hk
    -- all forms of the corner but one contain the vertex
    have most : ∃ i, ∀ j, j ≠ i → W (.inl j) (.inr a) := by
      by_contra q; push Not at q
      obtain ⟨j1, -, w1⟩ := q 0
      obtain ⟨j2, n2, w2⟩ := q j1
      let φ : {f // W f (.inr a)} → Fin (D + 1) := fun f => f.1.elim id fun _ => j1
      have φi : Function.Injective φ := by
        rintro ⟨m | k1, w⟩ ⟨m' | k2, w'⟩ e
        · exact Subtype.ext (congrArg Sum.inl e)
        · have e : m = j1 := e; subst e; exact absurd w w1
        · have e : j1 = m' := e; subst e; exact absurd w' w1
        · have e1 := (uk k1 w).symm.trans (uk k2 w')
          exact Subtype.ext (congrArg Sum.inr (congrArg Prod.snd (Sum.inr.inj e1)))
      have : Finite {f // W f (.inr a)} := Finite.of_injective φ φi
      have φb := (Nat.bijective_iff_injective_and_card φ).2 ⟨φi, by rw [C.P1 a]; simp⟩
      obtain ⟨⟨m | k1, w⟩, e⟩ := φb.2 j2
      · have e : m = j2 := e; subst e; exact w2 w
      · exact n2 (show j1 = j2 from e).symm
    obtain ⟨i, hi⟩ := most
    refine fin (g, q0) i fun j hj => ?_
    obtain ⟨j', h', -⟩ : ∃ j', X.c (h * g, q0) j' = X.c (g, q0) j ∧ W (.inl j') (.inr a) := a3 (.inl (X.c (g, q0) j)) ⟨j, rfl, hi j hj⟩ (by rw [f1k]; exact Sum.inl_ne_inr)
    have := X.lj h'; subst this; exact h'

/-- THE BASE FAMILY MOVES WITH THE STATE -/
theorem base_top [Nontrivial Q] (hD : 1 ≤ D) (SR : SRl X H (Pi.single 0 1) u) (R : Frm X H u T q0 F) (C : CF (-1) xc lc W) (br : Bri W)
    (cc : ∀ g v i, X.c (sh g v) i = g • X.c v i) (hH : ∀ g n y, H (g • n) ⬝ᵥ T g y = H n ⬝ᵥ y) (uT : ∀ g v, u (sh g v) = T g (u v))
    (ar : ∀ (g : G) i, Reg E0 H0 fun y => (g • y).1 i) (Hr : ∀ n a, Reg E0 H0 fun _ => H n a) (ur : ∀ v a, Reg E0 H0 fun _ => u v a) (Fr : ∀ g i j, Reg E0 H0 fun _ => F g i j)
    (nf : ∀ g v i, sh g v = X.fl v i → ∀ y : Basic E0 H0, g • y ≠ y)
    (k1 : ∀ y g k v, v ≠ (g, q0) → 0 < cK F lc y g (.inr k) ⬝ᵥ u v) (k2 : ∀ y g g' k v, g' ≠ g → 0 < cK F lc y g (.inr k) ⬝ᵥ bK F xc y g' (some v))
    (l1 : ∀ y g f v, (∀ j, X.c (g, q0) j ≠ f) → 0 < H f ⬝ᵥ bK F xc y g (some v)) (b0 : ∀ y g v, 0 < bK F xc y g (some v) 0) :
    GTop T (tX u q0 F xc) (tL H F lc) (tZ X q0 W) := by
  classical
  choose γ g1 g2 using br
  have S := base_star hD SR R C k1 k2 l1
  have Fi : ∀ g i j, Reg E0 H0 fun _ => iv (F g) i j := fun g i j => Reg.iv (A := fun _ => F g) (Fr g) (fun _ => R.d g) i j
  have bE : ∀ y g w, tX u q0 F xc y (bl q0 g w) = bK F xc y g (some w) := fun y g w => by rcases w with a | b <;> rfl
  have P : ∀ y, Pol (tX u q0 F xc y) (tL H F lc y) := fun y => by
    have := pol_rn (S y).pol (tE (G := G) (A := A) (G0 := G0) (q0 := q0)) (Equiv.refl (N ⊕ G × K))
    have e1 : (fun i => stX (x0K u q0) (bK F xc y) (tE i)) = tX u q0 F xc y := funext fun i => by rcases i with ⟨g, a⟩ | ⟨g, q | a⟩ <;> rfl
    have e2 : (fun f => stL H (cK F lc y) (Equiv.refl (N ⊕ G × K) f)) = tL H F lc y := funext fun i => by rcases i with n | p <;> rfl
    rw [e1, e2] at this; exact this
  have tb : ∀ y f v, tL H F lc y f ⬝ᵥ tX u q0 F xc y v = 0 ↔ tZ X q0 W f v := fun y f v => by
    rcases bl_or q0 v with ⟨g, w, rfl⟩ | ⟨g, q, rfl⟩
    · rw [bE]
      rcases f with n | ⟨g', k⟩
      · refine ((S y).tab (.inl n) (.inr (g, w))).trans (Iff.trans ?_ (tz_l X q0 W n g w).symm)
        exact exists_congr fun j => and_congr_right' (by rw [cb R]; exact C.tab _ _ _)
      · refine ((S y).tab (.inr (g', k)) (.inr (g, w))).trans (Iff.trans ?_ (tz_r X q0 W _ g w).symm)
        exact and_congr_right' (by rw [cb R]; exact C.tab _ _ _)
    · rcases f with n | ⟨g', k⟩
      · exact (SR.un _ _).2
      · exact iff_of_false (k1 y g' k _ fun h => q.2 (congrArg Prod.snd h)).ne' id
  have P1 := tz_card X q0 W C.P1
  have bKr : ∀ g o a, Reg E0 H0 fun y => bK F xc y g o a := fun g o a => Reg.dot (fun j => Fr g a j) fun j => reg_comp (C.xr o j) (ar g⁻¹)
  refine ⟨⟨P, tb, fun v a => ?_, fun f a => ?_, P1, ⟨tz_con X q0 W γ g1 g2 C.con, _, _, ln_edg X q0 W γ g1 g2 (1, q0) 0⟩, ?_⟩, tz_act X q0 W cc, ?_, ?_, ?_, fun h v e => ?_⟩
  · rcases v with ⟨g, b⟩ | ⟨g, q | b⟩
    exacts [bKr _ _ _, ur _ _, bKr _ _ _]
  · rcases f with n | ⟨g, k⟩
    · exact Hr n a
    · exact Reg.dot (fun j => reg_comp (C.lr (.inr k) j) (ar g⁻¹)) fun j => Fi g j a
  · rintro y ⟨g, a⟩ z hz
    obtain ⟨c, hc⟩ := C.P3 (g⁻¹ • y) a (iv (F g) *ᵥ z) fun f h1 ⟨b, h2⟩ => by
      rw [← iv_dot]
      rcases f with j | k
      · have := hz (.inl (X.c (g, q0) j)) ⟨j, rfl, h1⟩ ⟨(g, .inr b), j, rfl, h2⟩
        exact (congrArg (· ⬝ᵥ z) (ck_h R C y g j)).trans this
      · exact hz (.inr (g, k)) ⟨rfl, h1⟩ ⟨(g, .inr b), rfl, h2⟩
    refine ⟨c, ?_⟩
    have := congrArg (F g *ᵥ ·) hc
    simp only [iv_app R, Matrix.mulVec_smul] at this
    exact this
  · have mv : ∀ (h g : G) (y : Basic E0 H0) o, bK F xc (h • y) (h * g) o = T h (bK F xc y g o) := fun h g y o => by
      show F (h * g) *ᵥ xc ((h * g)⁻¹ • h • y) o = T h (F g *ᵥ xc (g⁻¹ • y) o)
      rw [R.w4, smul_smul, _root_.mul_inv_rev, inv_mul_cancel_right]
    rintro h y (⟨g, a⟩ | ⟨g, q | a⟩)
    exacts [mv h g y _, uT h (g, q.1), mv h g y _]
  · rintro h y (n | ⟨g, k⟩) z
    · exact hH h n z
    · show (lc ((h * g)⁻¹ • h • y) (.inr k) ᵥ* iv (F (h * g))) ⬝ᵥ T h z = (lc (g⁻¹ • y) (.inr k) ᵥ* iv (F g)) ⬝ᵥ z
      have e : iv (F (h * g)) *ᵥ T h z = iv (F g) *ᵥ z := by
        conv_lhs => rw [← iv_app R g z, ← R.w4]
        exact app_iv R _ _
      rw [iv_dot, iv_dot, e, smul_smul, _root_.mul_inv_rev, inv_mul_cancel_right]
  · rintro y (⟨g, a⟩ | ⟨g, q | a⟩)
    · exact b0 _ _ _
    · show 0 < u (g, q.1) 0
      rw [← s0_dot (u _), SR.us]; exact one_pos
    · exact b0 _ _ _
  · intro y hy
    have ef := edge_facets (P y) (g := .inr v) (g' := .inr (sh h v)) (by simp only [tb]; exact P1 v) (fun k => e.1 (Sum.inr.inj k)) (by simp only [tb]; exact e.2)
    simp only [tb, ne_eq] at ef
    obtain ⟨v', i, q⟩ := nf_edge hD C y cc e ef
    exact nf h v' i q y hy

end

end PT4.Gf
