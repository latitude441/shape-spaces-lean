/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.NamelessSpaces.CutStarC
public import Library.TwoPolygonsJointAll.SmallFunctions
public import Library.TwoPolygonsJointAll.Definable
public import Library.GroupWithMarkedFaces.AssemblyForm

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # Nameless spaces: cut star

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology PT4.Ari

set_option linter.unusedSectionVars false

namespace PL.N2.St

open PT4.Dm PT4.Jc PT4.Syd PT4.Fp PT4.Gf

open PT4.Fdm (TabR)

section

variable {D : ℕ} {G Q A Φ : Type} [Group G] [Fintype G] [Fintype Q] [Fintype A] [Fintype Φ] [MulAction G A] [MulAction G Φ]

variable {Z : Φ → A ⊕ (G × Q) → Prop}

/-- the group of a carrier acts on the table Z of facets and vertices. `V_0 = G x Q` with `g (h, q) = (g h, q)`: this is (G1), G acts freely on
`V_0`, and Q is a set of representatives. (G2): two edges with the common end v in one orbit are equal. (G3): an element that keeps an edge keeps each facet that
contains the edge. -/
structure GC (Z : Φ → A ⊕ (G × Q) → Prop) : Prop where
  zg : ∀ (g : G) f u, Z (g • f) (av g u) ↔ Z f u
  g2 : ∀ (g : G) v w w', Edg Z v w → Edg Z v w' → s(sh g v, sh g w) = s(v, w') → w = w'
  g3 : ∀ (g : G) v w, Edg Z v w → s(sh g v, sh g w) = s(v, w) → ∀ f, Z f (.inr v) → Z f (.inr w) → g • f = f

theorem GC.zr (S : GC Z) (g : G) (f) (v : G × Q) : Z (g • f) (.inr (sh g v)) ↔ Z f (.inr v) := S.zg g f (.inr v)

theorem GC.edg (S : GC Z) (g : G) {v w : G × Q} (h : Edg Z v w) : Edg Z (sh g v) (sh g w) := by
  refine ⟨fun q => h.1 (sh_inj g q), fun u hu => ?_⟩
  obtain ⟨u', rfl⟩ : ∃ u', av g u' = u := by
    rcases u with a | c
    · exact ⟨.inl (g⁻¹ • a), congrArg Sum.inl (smul_inv_smul g a)⟩
    · exact ⟨.inr (sh g⁻¹ c), congrArg Sum.inr (sh_inv g c)⟩
  rcases h.2 u' fun f a b => (S.zg g f u').1 (hu _ ((S.zr g f v).2 a) ((S.zr g f w).2 b)) with rfl | rfl
  exacts [.inl rfl, .inr rfl]

/-- THE NAMES WITH THE GROUP -/
theorem namesC (S : GC Z) (h1 : ∀ g, Nat.card {f // Z f (.inr g)} = D + 1)
    (h2 : ∀ g g', Edg Z g g' → ∃ f1, Z f1 (.inr g) ∧ ¬ Z f1 (.inr g') ∧ ∀ f, Z f (.inr g) → f ≠ f1 → Z f (.inr g')) (h3 : ∀ u u', (∀ f, Z f u → Z f u') → u' = u)
    (h4 : ∀ g g', Relation.ReflTransGen (Edg Z) g g') (h5 : ∃ g g', Edg Z g g') :
    ∃ (L : Type) (_ : Fintype L) (_ : MulAction G L) (J : Q → Type) (_ : ∀ q, Fintype (J q)) (C : CombJ D (G × Q) Φ L A fun v => J v.2), Nonempty L ∧ (∀ v f, Z f (.inr v) ↔ ∃ m, C.Hv v m = f) ∧ (∀ f a, C.Zn f a ↔ Z f (.inl a)) ∧
      (∀ (g : G) v m, C.Hv (sh g v) m = g • C.Hv v m) ∧ (∀ (g : G) (v : G × Q) (j : J v.2), C.ed (sh g v) j = g • C.ed v j) ∧ (∀ (g : G) (l : L) i, C.tri (g • l) i = g • C.tri l i) ∧ (∀ (g : G) (v : G × Q) (a b : J v.2), g • C.ed v a = C.ed v b → a = b) ∧
      (∀ l, Edg Z (C.e0 l) (C.e1 l)) ∧ (∀ v w, Edg Z v w → ∃ l, s(v, w) = s(C.e0 l, C.e1 l)) ∧ (∀ l f, (Z f (.inr (C.e0 l)) ∧ Z f (.inr (C.e1 l))) ↔ ∃ i, C.tri l i = f) ∧
      ∀ (g : G) (l : L), s(C.e0 (g • l), C.e1 (g • l)) = s(sh g (C.e0 l), sh g (C.e1 l)) := by
  classical
  have sw : ∀ {g g'}, Edg Z g g' → Edg Z g' g := fun h => ⟨h.1.symm, fun u hu => (h.2 u fun f a b => hu f b a).symm⟩
  let L : Type := {e : Sym2 (G × Q) // ∃ v w, e = s(v, w) ∧ Edg Z v w}
  let actL : MulAction G L :=
    { smul := fun g l => ⟨l.1.map (sh g), by obtain ⟨_, v, w, rfl, h⟩ := l; exact ⟨_, _, rfl, S.edg g h⟩⟩
      one_smul := fun l => Subtype.ext (by
        show l.1.map (sh 1) = l.1
        rw [show (sh (1 : G) : G × Q → G × Q) = id from funext fun v => Prod.ext (one_mul _) rfl, Sym2.map_id]; rfl)
      mul_smul := fun g h l => Subtype.ext (by
        show l.1.map (sh (g * h)) = (l.1.map (sh h)).map (sh g)
        rw [Sym2.map_map]; congr 1; exact funext fun v => Prod.ext (mul_assoc _ _ _) rfl) }
  have smL : ∀ (g : G) (l : L), (g • l).1 = l.1.map (sh g) := fun _ _ => rfl
  choose e0 e1 he hE using fun l : L => l.2
  let En : ∀ q : Q, Fin (D + 1) ≃ {f // Z f (.inr ((1 : G), q))} := fun q => have := Finite.of_fintype {f // Z f (.inr ((1 : G), q))}; (Finite.equivFinOfCardEq (h1 _)).symm
  let Hv : G × Q → Fin (D + 1) → Φ := fun v m => v.1 • (En v.2 m).1
  have Hvi : ∀ v, Function.Injective (Hv v) := fun v m m' h => (En v.2).injective (Subtype.ext (MulAction.injective v.1 h))
  have HvZ : ∀ v m, Z (Hv v m) (.inr v) := fun v m => by have := (S.zr v.1 _ _).2 (En v.2 m).2; rwa [sh_base] at this
  have HvS : ∀ v f, Z f (.inr v) ↔ ∃ m, Hv v m = f := fun v f => ⟨fun h => ?_, by rintro ⟨m, rfl⟩; exact HvZ v m⟩
  swap
  · have h' : Z (v.1⁻¹ • f) (.inr ((1 : G), v.2)) := by
      have := (S.zr v.1⁻¹ f v).2 h
      rwa [show sh v.1⁻¹ v = ((1 : G), v.2) from Prod.ext (inv_mul_cancel _) rfl] at this
    exact ⟨(En v.2).symm ⟨_, h'⟩, by simp only [Hv, Equiv.apply_symm_apply, smul_inv_smul]⟩
  -- the axis of an edge at an end
  have axx : ∀ v w, ∃ a : Fin (D + 1), Edg Z v w → ¬ Z (Hv v a) (.inr w) ∧ ∀ m, m ≠ a → Z (Hv v m) (.inr w) := fun v w => by
    by_cases k : Edg Z v w
    · obtain ⟨f1, a1, a2, a3⟩ := h2 v w k
      obtain ⟨a, rfl⟩ := (HvS v f1).1 a1
      exact ⟨a, fun _ => ⟨a2, fun m hm => a3 _ (HvZ v m) fun q => hm (Hvi v q)⟩⟩
    · exact ⟨0, fun q => absurd q k⟩
  choose ax hax using axx
  -- the common facets of an edge
  let co : L → Φ → Prop := fun l f => Z f (.inr (e0 l)) ∧ Z f (.inr (e1 l))
  have coE : ∀ (l : L) v w f, l.1 = s(v, w) → (co l f ↔ Z f (.inr v) ∧ Z f (.inr w)) := fun l v w f h => by
    rw [he l, Sym2.eq_iff] at h
    rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> simp only [co, a, b]
    exact and_comm
  have coG : ∀ (g : G) (l : L) f, co (g • l) (g • f) ↔ co l f := fun g l f => by
    rw [coE (g • l) (sh g (e0 l)) (sh g (e1 l)) _ (by rw [smL, he l, Sym2.map_mk]), S.zr, S.zr]
  have enu : ∀ l, ∃ t : Fin D → Φ, Function.Injective t ∧ ∀ f, co l f ↔ ∃ i, t i = f := fun l => by
    refine ⟨fun i => Hv (e0 l) ((ax (e0 l) (e1 l)).succAbove i), fun i i' h => Fin.succAbove_right_injective (Hvi _ h), fun f => ⟨fun ⟨a, b⟩ => ?_, ?_⟩⟩
    · obtain ⟨m, rfl⟩ := (HvS _ _).1 a
      obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq (x := m) (y := ax (e0 l) (e1 l)) fun q => (hax _ _ (hE l)).1 (by rw [← q]; exact b)
      exact ⟨i, by simp only [hi]⟩
    · rintro ⟨i, rfl⟩; exact ⟨HvZ _ _, (hax _ _ (hE l)).2 _ (Fin.succAbove_ne _ _)⟩
  choose t0 t0i t0S using enu
  have stab : ∀ (g : G) (l : L) f, g • l = l → co l f → g • f = f := fun g l f hl hf => by
    have h := congrArg Subtype.val hl
    rw [smL, he l, Sym2.map_mk] at h
    exact S.g3 g _ _ (hE l) h f hf.1 hf.2
  let rp : L → L := fun l => Quotient.out (Quotient.mk (MulAction.orbitRel G L) l)
  have rpG : ∀ (g : G) l, rp (g • l) = rp l := fun g l => congrArg Quotient.out (Quotient.sound (s := MulAction.orbitRel G L) (MulAction.mem_orbit l g))
  have gpx : ∀ l, ∃ g : G, g • rp l = l := fun l => by
    obtain ⟨g, hg⟩ : rp l ∈ MulAction.orbit G l := Quotient.mk_out (s := MulAction.orbitRel G L) l
    exact ⟨g⁻¹, by rw [← hg]; exact inv_smul_smul g l⟩
  choose gp hgp using gpx
  let tri : L → Fin D → Φ := fun l i => gp l • t0 (rp l) i
  have triG : ∀ (g : G) l i, tri (g • l) i = g • tri l i := fun g l i => by
    show gp (g • l) • t0 (rp (g • l)) i = g • gp l • t0 (rp l) i
    have h2 := hgp (g • l)
    rw [rpG] at h2 ⊢
    have h3 : ((g * gp l)⁻¹ * gp (g • l)) • rp l = rp l := by rw [mul_smul, h2, inv_smul_eq_iff, mul_smul, hgp]
    have h4 := stab _ _ (t0 (rp l) i) h3 ((t0S _ _).2 ⟨i, rfl⟩)
    rw [mul_smul, inv_smul_eq_iff, mul_smul] at h4; exact h4
  have trii : ∀ l, Function.Injective (tri l) := fun l i i' h => t0i _ (MulAction.injective _ h)
  have triS : ∀ l f, co l f ↔ ∃ i, tri l i = f := fun l f => by
    have h := coG (gp l) (rp l) ((gp l)⁻¹ • f)
    rw [hgp, smul_inv_smul] at h
    rw [h, t0S]
    exact exists_congr fun i => ⟨fun k => by show gp l • _ = f; rw [k, smul_inv_smul], fun k => by rw [← k]; exact (inv_smul_smul _ _).symm⟩
  -- the edges at a corner
  let J : Q → Type := fun q => {w : G × Q // Edg Z ((1 : G), q) w}
  let ot : ∀ v : G × Q, J v.2 → G × Q := fun v j => sh v.1 j.1
  have otE : ∀ v j, Edg Z v (ot v j) := fun v j => by have := S.edg v.1 j.2; rwa [sh_base] at this
  let ed : ∀ v : G × Q, J v.2 → L := fun v j => v.1 • (⟨s(((1 : G), v.2), j.1), _, _, rfl, j.2⟩ : L)
  have ed1 : ∀ v j, (ed v j).1 = s(v, ot v j) := fun v j => by
    show Sym2.map (sh v.1) s(((1 : G), v.2), j.1) = _
    rw [Sym2.map_mk, sh_base]
  have oti : ∀ v (j j' : J v.2), ot v j = ot v j' → j = j' := fun v j j' h => Subtype.ext (sh_inj _ h)
  have coed : ∀ v (j : J v.2) f, co (ed v j) f ↔ Z f (.inr v) ∧ Z f (.inr (ot v j)) := fun v j f => coE _ _ _ _ (ed1 v j)
  choose q hq using fun v (l : J v.2) i => (HvS v (tri (ed v l) i)).1 ((coed v l _).1 ((triS _ _).2 ⟨i, rfl⟩)).1
  have tot : ∀ v (l : J v.2) i, Z (tri (ed v l) i) (.inr (ot v l)) := fun v l i => ((coed v l _).1 ((triS _ _).2 ⟨i, rfl⟩)).2
  have only : ∀ (l : L) v, (∀ i, ∃ m, Hv v m = tri l i) → v = e0 l ∨ v = e1 l := fun l v h => by
    have := (hE l).2 (.inr v) fun f a b => by obtain ⟨i, rfl⟩ := (triS l f).1 ⟨a, b⟩; exact (HvS _ _).2 (h i)
    simpa using this
  have mkJ : ∀ v w, Edg Z v w → ∃ a : J v.2, ot v a = w := fun v w h => by
    refine ⟨⟨sh v.1⁻¹ w, ?_⟩, sh_inv _ _⟩
    have := S.edg v.1⁻¹ h
    rwa [show sh v.1⁻¹ v = ((1 : G), v.2) from Prod.ext (inv_mul_cancel _) rfl] at this
  refine ⟨L, Fintype.ofFinite _, actL, J, fun v => Fintype.ofFinite _,
    { Hv := Hv, e0 := e0, e1 := e1, tri := tri, ed := ed, ax := fun v l => ax v (ot v l), q := q, Zn := fun f a => Z f (.inl a)
      qt := hq, qp := fun v => ⟨fun l l' h => ?_, fun l i i' h => ?_, fun l i h => ?_⟩, ei := fun v l l' h => ?_, hv := Hvi
      at0 := fun l => ?_, at1 := fun l => ?_, only := only, inj := fun v w h => ?_, ne := fun l => (hE l).1, bz := fun l b => ?_, bv := fun v b => ?_, fi := fun b b' h => ?_, con := fun v w => ?_ }, ?_, HvS, fun f a => Iff.rfl, fun g v m => ?_, fun g v j => ?_, triG, fun g v a b h => ?_, hE, fun v w h => ?_, triS, fun g l => ?_⟩
  · -- different edges at a corner have different axes
    have a1 := hax _ _ (otE v l); have a2 := hax _ _ (otE v l')
    have h : ax v (ot v l) = ax v (ot v l') := h
    have := (otE v l).2 (.inr (ot v l')) fun f b1 b2 => by
      obtain ⟨m, rfl⟩ := (HvS v f).1 b1
      exact a2.2 m fun k => a1.1 (by rw [h, ← k]; exact b2)
    rcases this with k | k
    · exact absurd (Sum.inr.inj k).symm (otE v l').1
    · exact (oti v _ _ (Sum.inr.inj k)).symm
  · exact trii (ed v l) (by rw [← hq, ← hq, h])
  · exact (hax _ _ (otE v l)).1 (by have := tot v l i; rw [← hq, h] at this; exact this)
  · have h := congrArg Subtype.val h
    rw [ed1, ed1, Sym2.congr_right] at h; exact oti v _ _ h
  · obtain ⟨a, ha⟩ := mkJ _ _ (hE l); exact ⟨a, Subtype.ext (by rw [ed1, ha, he l])⟩
  · obtain ⟨a, ha⟩ := mkJ _ _ (sw (hE l)); exact ⟨a, Subtype.ext (by rw [ed1, ha, he l, Sym2.eq_swap])⟩
  · have := h3 (.inr v) (.inr w) fun f hf => by obtain ⟨m, rfl⟩ := (HvS v f).1 hf; exact (HvS _ _).2 (h m)
    exact (Sum.inr.inj this).symm
  · by_contra k; push Not at k
    have := (hE l).2 (.inl b) fun f a c => by obtain ⟨i, rfl⟩ := (triS l f).1 ⟨a, c⟩; exact k i
    simp at this
  · by_contra k; push Not at k
    have := h3 (.inr v) (.inl b) fun f hf => by obtain ⟨m, rfl⟩ := (HvS v f).1 hf; exact k m
    simp at this
  · exact Sum.inl.inj (h3 _ _ h)
  · have st : ∀ a b, Edg Z a b → ∃ l : L, (a = e0 l ∧ b = e1 l) ∨ (a = e1 l ∧ b = e0 l) := fun a b hab => by
      let l : L := ⟨s(a, b), a, b, rfl, hab⟩
      have h := he l
      exact ⟨l, Sym2.eq_iff.1 h⟩
    induction h4 v w with
    | refl => exact .refl
    | tail _ hab ih => exact ih.tail (st _ _ hab)
  · obtain ⟨a, b, hab⟩ := h5; exact ⟨⟨s(a, b), a, b, rfl, hab⟩⟩
  · exact mul_smul g v.1 _
  · exact mul_smul g v.1 _
  · have h := congrArg Subtype.val h
    rw [smL, ed1, ed1, Sym2.map_mk] at h
    exact oti v _ _ (S.g2 g v _ _ (otE v a) (otE v b) h)
  · let l : L := ⟨s(v, w), v, w, rfl, h⟩
    exact ⟨l, he l⟩
  · show s(e0 (g • l), e1 (g • l)) = _
    rw [← he, smL, he l, Sym2.map_mk]

end

section

variable {st : Type} [Fintype st] {E0 H0 : Finset (MvPolynomial st ℚ)}

theorem cont_ae {k : Type} (P : MvPolynomial k ℚ) : Continuous fun y : k → ℝ => MvPolynomial.aeval y P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.aeval_C]; exact continuous_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X]; exact hp.mul (continuous_apply i)

/-- a positive regular function on a closed basic set is at least `1/(C (1+|y|^2)^m)`; by the theorem `PT4.Jl.smallFun` -/
theorem eps_low (cl : IsClosed (Basic E0 H0)) {r : Basic E0 H0 → ℝ} (rr : Reg E0 H0 r) (r0 : ∀ y, 0 < r y) :
    ∃ c m : ℕ, 0 < c ∧ 0 < m ∧ ∀ y : Basic E0 H0, ((c : ℝ) * (1 + ∑ i, y.1 i ^ 2) ^ m)⁻¹ ≤ r y := by
  obtain ⟨p, q, h⟩ := rr
  let P : MvPolynomial (st ⊕ Unit) ℚ := MvPolynomial.rename Sum.inl p * MvPolynomial.rename Sum.inl q - MvPolynomial.X (.inr ()) * MvPolynomial.rename Sum.inl q ^ 2
  have Pv : ∀ (y : st → ℝ) (e : ℝ), MvPolynomial.aeval (Sum.elim y fun _ => e : st ⊕ Unit → ℝ) P = ev y p * ev y q - e * ev y q ^ 2 := fun y e => by
    simp only [P, map_sub, map_mul, map_pow, MvPolynomial.aeval_rename, MvPolynomial.aeval_X, Sum.elim_comp_inl, Sum.elim_inr, ev]
  obtain ⟨c, m, c0, m0, k⟩ := PT4.Jl.smallFun st (Basic E0 H0) cl (PT4.Jc.dn_to (basic_dn E0 H0)) {z | 0 < MvPolynomial.aeval z P} (PT4.Jc.dn_to (Dn.pos P)) (fun y0 hy => by
    have h0 : 0 < ev y0 p * ev y0 q - 0 * ev y0 q ^ 2 := by
      obtain ⟨a, b⟩ := h ⟨y0, hy⟩
      have := r0 ⟨y0, hy⟩
      rw [b] at this
      have : 0 < ev y0 p / ev y0 q * (ev y0 q * ev y0 q) := mul_pos this (mul_self_pos.2 a)
      rw [← mul_assoc, div_mul_cancel₀ _ a] at this
      linarith
    have ct : Continuous fun z : (st → ℝ) × ℝ => MvPolynomial.aeval (Sum.elim z.1 fun _ => z.2 : st ⊕ Unit → ℝ) P := by
      have c1 : Continuous fun z : (st → ℝ) × ℝ => (Sum.elim z.1 fun _ => z.2 : st ⊕ Unit → ℝ) := continuous_pi fun i => by
        rcases i with i | i
        · exact (continuous_apply i).comp continuous_fst
        · exact continuous_snd
      exact (cont_ae P).comp c1
    have ev0 : ∀ᶠ z : (st → ℝ) × ℝ in 𝓝 (y0, 0), 0 < MvPolynomial.aeval (Sum.elim z.1 fun _ => z.2 : st ⊕ Unit → ℝ) P :=
      ct.continuousAt.eventually (lt_mem_nhds (by simp only [Pv]; exact h0))
    rw [nhds_prod_eq] at ev0
    obtain ⟨U, hU, W, hW, h3⟩ := eventually_prod_iff.1 ev0
    obtain ⟨e0, e1, h4⟩ := Metric.eventually_nhds_iff.1 hW
    exact ⟨_, hU, e0, e1, fun y hy e he he' => h3 hy.1 (h4 (by rw [Real.dist_eq, sub_zero, abs_of_pos he]; exact he'))⟩)
  refine ⟨c, m, c0, m0, fun y => ?_⟩
  have b0 : 0 < (c : ℝ) * (1 + ∑ i, y.1 i ^ 2) ^ m := mul_pos (by exact_mod_cast c0) (pow_pos (add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ => sq_nonneg _)) _)
  have := k y.1 y.2 _ (inv_pos.2 b0) (one_div _).ge
  have this : 0 < MvPolynomial.aeval (Sum.elim y.1 fun _ => ((c : ℝ) * (1 + ∑ i, y.1 i ^ 2) ^ m)⁻¹ : st ⊕ Unit → ℝ) P := this
  rw [Pv] at this
  obtain ⟨a, b⟩ := h y
  have q2 : 0 < ev y.1 q ^ 2 := by positivity
  rw [b, div_eq_mul_inv, show ev y.1 p * (ev y.1 q)⁻¹ = (ev y.1 p * ev y.1 q) / ev y.1 q ^ 2 by field_simp, le_div_iff₀ q2]
  linarith

theorem eps_reg (c m : ℕ) (c0 : 0 < c) : Reg E0 H0 fun y => ((c : ℝ) * (1 + ∑ i, y.1 i ^ 2) ^ m)⁻¹ := by
  refine ⟨1, MvPolynomial.C (c : ℚ) * (1 + ∑ i, MvPolynomial.X i ^ 2) ^ m, fun y => ?_⟩
  have b0 : 0 < (c : ℝ) * (1 + ∑ i, y.1 i ^ 2) ^ m := mul_pos (by exact_mod_cast c0) (pow_pos (add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ => sq_nonneg _)) _)
  have e : ev y.1 (MvPolynomial.C (c : ℚ) * (1 + ∑ i, MvPolynomial.X i ^ 2) ^ m) = c * (1 + ∑ i, y.1 i ^ 2) ^ m := by simp [ev]
  exact ⟨by rw [e]; exact b0.ne', by rw [e]; simp [ev]⟩

end

variable {D : ℕ} {G Q A Φ st : Type} [Group G] [Fintype G] [Fintype Q] [Fintype A] [Fintype Φ] [MulAction G A] [MulAction G Φ] [Fintype st] {E0 H0 : Finset (MvPolynomial st ℚ)}

/-- LEMMA 3.4 (`lem:star`) OF THE PAPER.
SOURCE. In words: for a G-carrier `X_y`, y in S, the integer omega, the vectors `a^r_l`, the number kappa and the function
`eps(y) = 1/(C (1+|y|^2)^m)` can be chosen such that (a) `K_y`, which is `X_y` cut by all `E^r_l >= 0` and all `h_v >= 0`, is a d-polytope with a face lattice
that does not depend on y, with the stated vertices, the simple facets `P_v` with exactly the facets `I_v`, and the disjoint `U_v` on which all other
forms are positive; (b) for each v in V_0 the family of stars `(h_v; I_v)` has hosts for each N.
HAND PROOF. `C.Hv v` are the d facets at v, `C.tri l` the d-1 facets that contain the edge l (`namesC`). Take omega = 40. For each orbit of edges take vectors
`a^r` such that the corner `{z >= 0, <a^r, z> >= 1}` is simple with all facets, also after a small change (`TabR`), with the condition on the triples.
In the coordinates `H/eps`, 1 the star at v for kappa = eps = 0 is `LSD`. By (G2) the edges at v are in different orbits, so by the host theorem there
are rational vectors near the start values for which the limit stars at all v are good at the same time (`goodTablesD`). A simple polytope keeps its
incidences after a small change (`starVert`). Choose a rational kappa below the finitely many tolerances. In the same coordinates `tau_l` has the constant
-1 or 1 and all other coordinates at most eps times a regular function (`bdd2`), so for eps below a positive regular function `eps1` the star of `(h_v; I_v)` is within
kappa of the limit star. This gives (b) and the table of `P_v`. For (a): near the edge l the form `kappa eta tau_l` is at most 2 kappa, and away from l the sum of
the `H`, H over l, is large against eps (`lcK_of`). So on `U_v` all forms outside of `I_v` are positive (`farL`), and `K_y` is generated by the vertices
outside `V_0` and by the `P_v`: a further vertex would lie on a cut near one edge, and there are at most d-1 forms (`extrL`, `k1L`). The incidences of the vertices and of
the facets determine them (`pol_K`). At last `eps1` is at least `1/(C (1+|y|^2)^m)` on the closed set S (`eps_low`, by the `PT4.Jl.smallFun`).
FIDELITY. d = D+1 >= 4. S is a closed basic set over Q, not empty (the closed model that the paper fixes in its Section "Reductions"). A point x of
R^d is the vector (1, x) in EV (D+2); the form 1 is `Pi.single 0 1`. The carrier: `TopFam` is a family of d-polytopes with one table Z, regular vertices `x` and
regular facet forms `h` with (P1), (P2), (P3), and V_0 has an edge (this follows from (G4)); `x1` says that the first coordinate is 1; `GC` is the action on the names, with V_0 = G x Q ((G1)), (G2) and (G3). The
theorem does not use the equation `(X_gy)_ga = g (X_y)_a`, (G4), or that an element that keeps an edge is a reflection, so these are not hypotheses. `h` can be any regular facet forms with this table, in particular the
forms `H_F` of the paper. `th y l` is `tau_l[y]`: the theorem holds for each regular family of forms with the values -1 and 1 at the ends of l, in particular for the printed one. `w y l r` is the slope
`eta_r(y)` of the r-th cut at l: any regular functions with values in [-1,1], in particular the two printed lists on the chosen edges and the slopes that G carries to
the other edges. The number of cuts `3 + |mu o|` depends on the orbit o of the edge, as in the paper. The vectors belong to the orbit, `a^r_{gl,gH} = a^r_{l,H}`, by `C.tri (g l) i = g C.tri l i`.
`tr` is a finite list of triples (first cut, r2, r3); it contains the triples of the equation for `a^{r1} - 2 a^{r2} + a^{r3}`. The conclusion is `Concl`; read its comment. `FServedG True` is the
statement that the family of stars has hosts with at least M vertices, with (H1), (H2), (H3), and it has a further rigidity clause that the paper does not ask for here.
No cited theorem is a hypothesis. The proof is uniform in d, G, S and the carrier. -/
theorem lem_star (hD : 3 ≤ D) (cl : IsClosed (Basic E0 H0)) (hne : (Basic E0 H0).Nonempty)
    {x : Basic E0 H0 → A ⊕ (G × Q) → EV (D + 2)} {h : Basic E0 H0 → Φ → EV (D + 2)} {Z : Φ → A ⊕ (G × Q) → Prop}
    (TF : TopFam E0 H0 x h Z) (x1 : ∀ y V, x y V 0 = 1) (S : GC Z) :
    ∃ (L : Type) (_ : Fintype L) (_ : MulAction G L) (J : Q → Type) (_ : ∀ q, Fintype (J q)) (C : CombJ D (G × Q) Φ L A fun v => J v.2),
      -- the names: `C.Hv v` the facets at v, L the edges of the graph of V_0, `C.tri l` the d-1 facets that contain the edge l
      ((∀ v f, Z f (.inr v) ↔ ∃ m, C.Hv v m = f) ∧ (∀ l, Edg Z (C.e0 l) (C.e1 l)) ∧ (∀ v w, Edg Z v w → ∃ l, s(v, w) = s(C.e0 l, C.e1 l)) ∧
        (∀ l f, (Z f (.inr (C.e0 l)) ∧ Z f (.inr (C.e1 l))) ↔ ∃ i, C.tri l i = f) ∧ (∀ (g : G) l i, C.tri (g • l) i = g • C.tri l i) ∧
        ∀ (g : G) l, s(C.e0 (g • l), C.e1 (g • l)) = s(sh g (C.e0 l), sh g (C.e1 l))) ∧
      -- for all lists of slopes, one length for each orbit of edges, all forms tau_l and all finite sets of triples of cuts
      ∀ (μ : MulAction.orbitRel.Quotient G L → Type) [∀ o, Fintype (μ o)] (K : MulAction.orbitRel.Quotient G L → Type) [∀ o, Finite (K o)]
        (th : Basic E0 H0 → L → EV (D + 2)) (w : Basic E0 H0 → (l : L) → (Fin 3 ⊕ μ (orbO G l)) → ℝ) (tr : ∀ o, K o → (Fin 3 ⊕ μ o) × (Fin 3 ⊕ μ o)),
        (∀ l a, Reg E0 H0 fun y => th y l a) → (∀ y l, th y l ⬝ᵥ x y (.inr (C.e0 l)) = -1) → (∀ y l, th y l ⬝ᵥ x y (.inr (C.e1 l)) = 1) →
        (∀ l r, Reg E0 H0 fun y => w y l r) → (∀ y l r, |w y l r| ≤ 1) → (∀ o k, (tr o k).1 ≠ .inl 0 ∧ (tr o k).2 ≠ .inl 0) →
        ∃ (Tb : (o : MulAction.orbitRel.Quotient G L) → (Fin 3 ⊕ μ o) → Fin D → ℝ) (κ : ℚ) (c m : ℕ),
          ((∀ o r i, 0 < Tb o r i ∧ ∃ x : ℚ, Tb o r i = x) ∧ (∀ o k i, Tb o (.inl 0) i - 2 * Tb o (tr o k).1 i + Tb o (tr o k).2 i ≠ 0) ∧ ∃ δ, ∀ o, TabR δ (Tb o)) ∧
          (0 < κ ∧ κ < 1) ∧ (0 < c ∧ 0 < m) ∧
          Concl C Tb h (Pi.single 0 1) (fun y a => x y (.inl a)) th w κ fun y => ((c : ℝ) * (1 + ∑ i, y.1 i ^ 2) ^ m)⁻¹ := by
  classical
  let y0 : Basic E0 H0 := ⟨_, hne.some_mem⟩
  have P := TF.pol
  have tab := TF.tab
  obtain ⟨L, iL, aL, J, iJ, C, neL, CH, CZ, g1, g2, g3, orb, ee, eA, co, ge⟩ := namesC (D := D) S TF.P1 (fun g g' hg => by
      obtain ⟨f1, a1, a2, a3⟩ := edge_facets (P y0) (g := .inr g) (g' := .inr g') (by simp only [tab]; exact TF.P1 g) (fun k => hg.1 (Sum.inr.inj k)) (by simp only [tab]; exact hg.2)
      simp only [tab, ne_eq] at a1 a2 a3
      exact ⟨f1, a1, a2, a3⟩)
    (fun u u' h => by
      obtain ⟨c, hc⟩ := (P y0).kv u (x y0 u') fun f hf => by rw [tab] at hf ⊢; exact h f hf
      exact (P y0).iv u u' c hc) TF.P2.1 TF.P2.2
  let s : EV (D + 2) := Pi.single 0 1
  have Xs : ∀ y v, s ⬝ᵥ x y v = 1 := fun y v => by rw [show s ⬝ᵥ x y v = x y v 0 from s0_dot _]; exact x1 y v
  have Xn : ∀ y f v, 0 ≤ h y f ⬝ᵥ x y v ∧ (h y f ⬝ᵥ x y v = 0 ↔ Z f v) := fun y f v => ⟨(P y).nn f v, tab y f v⟩
  have R0 : ∀ y, RlzJ C (h y) s (fun v => x y (.inr v)) fun a => x y (.inl a) := fun y => by
    refine ⟨fun n v => ⟨(Xn y n _).1, (Xn y n _).2.trans (CH v n)⟩, fun v z hz => ?_, fun v => Xs y _, fun n a => ⟨(Xn y n _).1, (Xn y n _).2.trans (CZ n a).symm⟩, fun a => Xs y _, fun a z hz => ?_, fun n hn z hz => ?_, (P y).jf, fun z hz => ?_⟩
    · exact (P y).kv (.inr v) z fun f hf => by rw [tab, CH] at hf; obtain ⟨m, rfl⟩ := hf; exact hz m
    · exact TF.P3 y a z fun f h1 ⟨g, h2⟩ => hz f ((CZ f a).2 h1) (by obtain ⟨m, hm⟩ := (CH g f).1 h2; exact ⟨g, m, hm⟩)
    · refine (P y).kf n z fun v hv => ?_
      rw [tab] at hv
      rcases v with a | v
      · exact hz a ((CZ n a).2 hv)
      · obtain ⟨m, hm⟩ := (CH v n).1 hv; exact absurd hm (hn v m)
    · obtain ⟨c, c0, hc⟩ := (P y).comp z hz
      refine ⟨fun v => c (.inr v), fun a => c (.inl a), fun v => c0 _, fun a => c0 _, ?_⟩
      rw [hc, Fintype.sum_sum_type]; exact add_comm _ _
  refine ⟨L, iL, aL, J, iJ, C, ⟨CH, ee, eA, co, g3, ge⟩, fun μ _ K _ th w tr Tr t0 t1 wr w1 tn => ?_⟩
  obtain ⟨Tb, κ, ε1, hT, hκ, ⟨r1, r0⟩, H⟩ := star (C := C) (K := K) hD hne orb TF.lr (fun a => reg_single 0 a) (fun v a => TF.xr _ _) (fun b a => TF.xr _ _) R0 Tr t0 t1 wr w1 tr tn
  obtain ⟨c, m, c0, m0, hc⟩ := eps_low cl r1 r0
  refine ⟨Tb, κ, c, m, hT, hκ, ⟨c0, m0⟩, H _ (eps_reg c m c0) fun y => ⟨inv_pos.2 ?_, hc y⟩⟩
  exact mul_pos (by exact_mod_cast c0) (pow_pos (add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ => sq_nonneg _)) _)

end PL.N2.St
