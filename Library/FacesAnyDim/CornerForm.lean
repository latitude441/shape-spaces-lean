/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacesAnyDim.MarkedFacets

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
`CF t xc lc W`: a family in the coordinates (h_0, .., h_D, s) of a simple vertex `none` = t e_s that is taken away; W is its table without this vertex; the clauses are (P1), the connected graph on the vertices of G that stay, the bridge (a neighbour of the vertex, off h_0 only), (P3), (P4).

An open family in the coordinates of one simple vertex.
A finite connected graph with two vertices has a vertex g0 whose removal leaves it connected (Mathlib). The path from g0 to another vertex begins with an edge g0 g1; exactly one of the D + 1 facets at g0 does not contain g1 (`edge_facets`); it gets the number 0. The matrix with the rows h_0, .., h_D, t s / s(g0), s the sum of all forms, is regular in y and invertible, since only the multiples of g0 are 0 on all h_j. A common facet of two neighbours g, g' other than g0 is not one of the h_j only, else g0 would be on all common facets. (P3): a facet at a in A with a vertex of G has by (P4) also one that is not g0.

Notes on the statements. The vertex, the numbers of its facets and the neighbour are the same for all y (they come from the table). No cited theorem.

=== STATEMENTS
* CF, cf_of, shear : An open family in the coordinates of one simple vertex. `CF t xc lc W`: a family in the coordinates (h_0, .., h_D, s) of a simple vertex `none` = t e_s that is taken away; W is its table without this vertex; the clauses are (P1), the connected graph on the vertices of G that stay, the bridge (a neighbour of the vertex, off h_0 only), (P3), (P4).
* leaf : a vertex whose removal leaves the graph connected, with a neighbour
-/

/-! # Faces any dim: corner form

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Dma

open PT4.Dm PT4.Fp PT4.Jc PT4.Dd

open PT4Fin (Eh hom)

open PT4.Pa (iv iv_mul mul_iv eqm eqm_apply eqm_symm)

open PT4.Fa (Reg.one Reg.zero Reg.dot Reg.inv Reg.iv)

section

variable {σ : Type} {E H : Finset (MvPolynomial σ ℚ)} {D : ℕ} {A G K : Type} [Fintype A] [Fintype G] [Fintype K]

/-- an edge of the table W that does not lie on the forms h_j only -/
def Eg (W : Fin (D + 1) ⊕ K → A ⊕ G → Prop) (g g' : G) : Prop :=
  g ≠ g' ∧ (∀ u, (∀ f, W f (.inr g) → W f (.inr g') → W f u) → u = .inr g ∨ u = .inr g') ∧ ∃ k, W (.inr k) (.inr g) ∧ W (.inr k) (.inr g')

/-- a family in the coordinates of the simple vertex `none` -/
structure CF (t : ℝ) (xc : Basic E H → Option (A ⊕ G) → EV (D + 2)) (lc : Basic E H → Fin (D + 1) ⊕ K → EV (D + 2)) (W : Fin (D + 1) ⊕ K → A ⊕ G → Prop) : Prop where
  cor : ∀ y, Cor1 t (xc y) (lc y)
  tab : ∀ y f v, lc y f ⬝ᵥ xc y (some v) = 0 ↔ W f v
  xr : ∀ v a, Reg E H fun y => xc y v a
  lr : ∀ f a, Reg E H fun y => lc y f a
  P1 : ∀ g, Nat.card {f // W f (.inr g)} = D + 1
  con : ∀ g g', Relation.ReflTransGen (Eg W) g g'
  bri : ∃ g1, (∀ m, W (.inl m) (.inr g1) ↔ m ≠ 0) ∧ ∀ u, (∀ m, m ≠ 0 → W (.inl m) u) → u = .inr g1
  P3 : ∀ y a z, (∀ f, W f (.inl a) → (∃ g, W f (.inr g)) → lc y f ⬝ᵥ z = 0) → ∃ c : ℝ, z = c • xc y (some (.inl a))
  P4k : ∀ k g, W (.inr k) (.inr g) → ∃ g', g' ≠ g ∧ W (.inr k) (.inr g')
  P4h : ∀ m, ∃ g, W (.inl m) (.inr g)

/-- a marked facet in these coordinates; it is not one of the h_j -/
structure MarkC (xc : Basic E H → Option (A ⊕ G) → EV (D + 2)) (W : Fin (D + 1) ⊕ K → A ⊕ G → Prop) {O : Type} (F : Basic E H → O → Fin D → ℝ) (e : O → A) : Prop where
  inj : Function.Injective e
  fac : ∃ k, ∀ v, W (.inr k) v ↔ ∃ o, v = .inl (e o)
  shp : ∀ y, ∃ (φ : Eh D →ₗ[ℝ] EV (D + 2)) (c : O → ℝ), Function.Injective φ ∧ ∀ o, 0 < c o ∧ φ (hom (F y) o) = c o • xc y (some (.inl (e o)))

end

section

variable {σ : Type} {E H : Finset (MvPolynomial σ ℚ)} {D : ℕ}

theorem edg_symm' {A G Φ : Type} {Z : Φ → A ⊕ G → Prop} {g g' : G} (h : Edg Z g g') : Edg Z g' g := ⟨h.1.symm, fun u hu => (h.2 u fun f a b => hu f b a).symm⟩

/-- a vertex whose removal leaves the graph connected, with a neighbour -/
theorem leaf {A G Φ : Type} [Fintype G] {Z : Φ → A ⊕ G → Prop} (h1 : ∀ g g', Relation.ReflTransGen (Edg Z) g g') (h2 : ∃ g g', Edg Z g g') :
    ∃ g0 g1 : G, Edg Z g0 g1 ∧ ∀ a b : {g // g ≠ g0}, Relation.ReflTransGen (fun a b : {g // g ≠ g0} => Edg Z a.1 b.1) a b := by
  classical
  obtain ⟨a, b, hab⟩ := h2
  let Gr : SimpleGraph G := { Adj := Edg Z, symm := ⟨fun _ _ h => edg_symm' h⟩, loopless := ⟨fun _ h => h.1 rfl⟩ }
  have : Nontrivial G := ⟨a, b, hab.1⟩
  have hC : Gr.Connected := { preconnected := fun g g' => (SimpleGraph.reachable_iff_reflTransGen g g').2 (h1 g g'), nonempty := ⟨a⟩ }
  obtain ⟨g0, h0⟩ := hC.exists_connected_induce_compl_singleton_of_finite_nontrivial
  obtain ⟨g, hg⟩ := exists_ne g0
  rcases Relation.ReflTransGen.cases_head (h1 g0 g) with q | ⟨g1, q, -⟩
  · exact absurd q.symm hg
  refine ⟨g0, g1, q, fun a b => ?_⟩
  have r := (SimpleGraph.reachable_iff_reflTransGen _ _).1 (h0.preconnected ⟨a.1, a.2⟩ ⟨b.1, b.2⟩)
  exact Relation.ReflTransGen.lift (fun z : ({g0}ᶜ : Set G) => (⟨z.1, z.2⟩ : {g // g ≠ g0})) (fun _ _ h => h) _ _ r

variable {A G Φ : Type} [Fintype A] [Fintype G] [Fintype Φ] {x : Basic E H → A ⊕ G → EV (D + 2)} {l : Basic E H → Φ → EV (D + 2)} {Z : Φ → A ⊕ G → Prop}

/-- THE FORM OF THE CORNER -/
theorem cf_of (hne : (Basic E H).Nonempty) (T : TopFam E H x l Z) (Q : P4 Z) {t : ℚ} (t0 : (t : ℝ) ≠ 0) :
    ∃ (G0 K : Type) (_ : Fintype G0) (_ : Fintype K) (xc : Basic E H → Option (A ⊕ G0) → EV (D + 2)) (lc : Basic E H → Fin (D + 1) ⊕ K → EV (D + 2)) (W : Fin (D + 1) ⊕ K → A ⊕ G0 → Prop),
      CF (t : ℝ) xc lc W ∧ ∀ (O : Type) (F : Basic E H → O → Fin D → ℝ) (e : O → A), Mark x Z F e → MarkC xc W F e := by
  classical
  let y0 : Basic E H := ⟨_, hne.some_mem⟩
  obtain ⟨g0, g1, h01, hcon⟩ := leaf T.P2.1 T.P2.2
  obtain ⟨f1, a1, a2, a3⟩ := edge_facets (T.pol y0) (g := .inr g0) (g' := .inr g1) (by simp only [T.tab]; exact T.P1 g0) (fun k => h01.1 (Sum.inr.inj k)) (by simp only [T.tab]; exact h01.2)
  simp only [T.tab, ne_eq] at a1 a2 a3
  -- the numbers of the facets at g0
  obtain ⟨En, hEn⟩ : ∃ En : Fin (D + 1) ≃ {f // Z f (.inr g0)}, (En 0).1 = f1 := by
    have : Finite {f // Z f (.inr g0)} := Finite.of_fintype _
    let En0 := (Finite.equivFinOfCardEq (T.P1 g0)).symm
    exact ⟨(Equiv.swap 0 (En0.symm ⟨f1, a1⟩)).trans En0, by simp⟩
  let G0 : Type := {g // g ≠ g0}
  let K : Type := {f // ¬ Z f (.inr g0)}
  let eF : Fin (D + 1) ⊕ K ≃ Φ := (Equiv.sumCongr En (Equiv.refl K)).trans (Equiv.sumCompl fun f => Z f (.inr g0))
  have eF1 : ∀ m, eF (.inl m) = (En m).1 := fun m => rfl
  have eF2 : ∀ k : K, eF (.inr k) = k.1 := fun k => rfl
  let j : A ⊕ G0 → A ⊕ G := Sum.map id Subtype.val
  have ji : Function.Injective j := Sum.map_injective.2 ⟨Function.injective_id, Subtype.val_injective⟩
  have j0 : ∀ v, j v ≠ .inr g0 := by
    rintro (a | g) h
    · exact Sum.inl_ne_inr h
    · exact g.2 (Sum.inr.inj h)
  let eV : Option (A ⊕ G0) ≃ A ⊕ G := Equiv.ofBijective (fun o => o.elim (.inr g0) j) ⟨by
    rintro (_ | v) (_ | w) h
    · rfl
    · exact absurd h.symm (j0 w)
    · exact absurd h (j0 v)
    · exact congrArg some (ji h), by
    rintro (a | g)
    · exact ⟨some (.inl a), rfl⟩
    · by_cases h : g = g0
      · exact ⟨none, by rw [h]; rfl⟩
      · exact ⟨some (.inr ⟨g, h⟩), rfl⟩⟩
  -- the frame
  let s : Basic E H → EV (D + 2) := fun y => ∑ f, l y f
  have sp : ∀ y v, 0 < s y ⬝ᵥ x y v := fun y v => by
    obtain ⟨f, hf⟩ := (T.pol y).dc.zx v
    rw [show s y ⬝ᵥ x y v = ∑ f, l y f ⬝ᵥ x y v from sum_dotProduct _ _ _]
    exact Finset.sum_pos' (fun f _ => (T.pol y).nn f v) ⟨f, Finset.mem_univ f, lt_of_le_of_ne ((T.pol y).nn f v) hf.symm⟩
  have sr : ∀ a, Reg E H fun y => s y a := fun a => by simp only [s, Finset.sum_apply]; exact Reg.sum _ fun f => T.lr f a
  let sN : Basic E H → EV (D + 2) := fun y => ((t : ℝ) * (s y ⬝ᵥ x y (.inr g0))⁻¹) • s y
  have sN0 : ∀ y, sN y ⬝ᵥ x y (.inr g0) = t := fun y => by rw [smul_dotProduct, smul_eq_mul, mul_assoc, inv_mul_cancel₀ (sp y _).ne', mul_one]
  have sNr : ∀ a, Reg E H fun y => sN y a := fun a => ((Reg.const t).mul (Reg.inv (Reg.dot sr (T.xr _)) fun y => (sp y _).ne')).mul (sr a)
  let M : Basic E H → Matrix (Fin (D + 2)) (Fin (D + 2)) ℝ := fun y => fm (fun m => l y (En m).1) (sN y)
  have Md : ∀ y, (M y).det ≠ 0 := fun y => fm_det (x := x y (.inr g0)) (by rw [sN0]; exact t0) fun z hz => (T.pol y).kv _ z fun f hf => by
    have := hz (En.symm ⟨f, (T.tab y f _).1 hf⟩); rwa [En.apply_symm_apply] at this
  have Mr : ∀ a b, Reg E H fun y => M y a b := fm_reg (fun m a => T.lr _ a) sNr
  let xc : Basic E H → Option (A ⊕ G0) → EV (D + 2) := fun y o => M y *ᵥ x y (eV o)
  let lc : Basic E H → Fin (D + 1) ⊕ K → EV (D + 2) := fun y f => l y (eF f) ᵥ* iv (M y)
  let W : Fin (D + 1) ⊕ K → A ⊕ G0 → Prop := fun f v => Z (eF f) (j v)
  have dt : ∀ y f o, lc y f ⬝ᵥ xc y o = l y (eF f) ⬝ᵥ x y (eV o) := fun y f o => iv_dot' (Md y) _ _
  have all : ∀ {q : Φ → Prop}, (∀ f, q (eF f)) → ∀ f, q f := fun h f => by have := h (eF.symm f); rwa [eF.apply_symm_apply] at this
  have off : ∀ f g, Z f (.inr g) → ∃ g' : G0, Z f (.inr g'.1) := fun f g h => by
    by_cases k : g = g0
    · obtain ⟨g', h1, h2⟩ := Q f g h; exact ⟨⟨g', by rw [← k]; exact h1⟩, h2⟩
    · exact ⟨⟨g, k⟩, h⟩
  refine ⟨G0, K, inferInstance, inferInstance, xc, lc, W, ⟨fun y => ⟨pol_rn (pol_tr (T.pol y) (Md y)) eV eF, ?_, fun m => ?_, fun k => ?_⟩, fun y f v => by rw [dt, T.tab]; rfl, fun v a => Reg.dot (fun b => Mr a b) (T.xr _), fun f a => Reg.dot (T.lr _) fun b => Reg.iv Mr Md b a,
    fun g => ?_, fun a b => ?_, ?_, fun y a z h => ?_, fun k g h => ?_, fun m => ?_⟩, fun O F e m => ⟨m.inj, ?_, fun y => ?_⟩⟩
  · -- the corner is t e_s
    show M y *ᵥ x y (.inr g0) = _
    funext a
    refine Fin.lastCases ?_ (fun m => ?_) a
    · rw [fm_l, sN0]; simp [ez]
    · rw [fm_c, (T.tab y _ _).2 (En m).2]; simp [ez, Fin.castSucc_ne_last]
  · -- the forms at the corner
    funext a
    have e : (l y (En m).1 ᵥ* iv (M y)) a = l y (En m).1 ⬝ᵥ (iv (M y) *ᵥ Pi.single a 1) := vm_app _ _ _
    show (l y (En m).1 ᵥ* iv (M y)) a = _
    rw [e, ← fm_c (fun m => l y (En m).1) (sN y), Matrix.mulVec_mulVec, mul_iv (Md y), Matrix.one_mulVec, eh, Pi.single_apply, Pi.single_apply]
    exact if_congr eq_comm rfl rfl
  · rw [dt]; exact lt_of_le_of_ne ((T.pol y).nn _ _) fun q => k.2 ((T.tab y _ _).1 q.symm)
  · exact (Nat.card_congr (eF.subtypeEquiv fun f => Iff.rfl)).trans (T.P1 g.1)
  · refine Relation.ReflTransGen.mono (p := Eg W) (fun a b h => ⟨fun q => h.1 (by rw [q]), fun u hu => ?_, ?_⟩) _ _ (hcon a b)
    · rcases h.2 (j u) (all (q := fun f => Z f (.inr a.1) → Z f (.inr b.1) → Z f (j u)) fun f => hu f) with q | q
      · exact .inl (ji q)
      · exact .inr (ji q)
    · by_contra k; push Not at k
      rcases h.2 (.inr g0) fun f h1 h2 => by_contra fun q => k ⟨f, q⟩ h1 h2 with q | q
      · exact a.2 (Sum.inr.inj q).symm
      · exact b.2 (Sum.inr.inj q).symm
  · refine ⟨⟨g1, h01.1.symm⟩, fun m => ⟨fun h q => a2 ?_, fun h => ?_⟩, fun u hu => ?_⟩
    · rw [q] at h; rw [← hEn]; exact h
    · exact a3 _ (En m).2 fun q => h (En.injective (Subtype.ext (q.trans hEn.symm)))
    · rcases h01.2 (j u) fun f b1 b2 => by
        have := hu (En.symm ⟨f, b1⟩) fun q => a2 (by rw [← hEn, ← q, En.apply_symm_apply]; exact b2)
        change Z (En (En.symm ⟨f, b1⟩)).1 (j u) at this
        rwa [En.apply_symm_apply] at this with q | q
      · exact absurd q (j0 u)
      · exact ji q
  · obtain ⟨c, hc⟩ := T.P3 y a (iv (M y) *ᵥ z) (all (q := fun f => Z f (.inl a) → (∃ g, Z f (.inr g)) → l y f ⬝ᵥ (iv (M y) *ᵥ z) = 0) fun f h1 ⟨g, h2⟩ => by rw [← iv_dot]; exact h f h1 (off _ g h2))
    refine ⟨c, ?_⟩
    have := congrArg (M y *ᵥ ·) hc
    simp only [Matrix.mulVec_mulVec, mul_iv (Md y), Matrix.one_mulVec, Matrix.mulVec_smul] at this
    exact this
  · obtain ⟨g', h1, h2⟩ := Q k.1 g.1 h
    exact ⟨⟨g', fun q => k.2 (q ▸ h2)⟩, fun q => h1 (congrArg Subtype.val q), h2⟩
  · exact off _ g0 (En m).2
  · obtain ⟨f, hf⟩ := m.fac
    refine ⟨⟨f, fun q => by obtain ⟨o, h⟩ := (hf _).1 q; exact Sum.inr_ne_inl h⟩, fun v => (hf (j v)).trans (exists_congr fun o => ⟨fun h => ji h, fun h => by rw [h]; rfl⟩)⟩
  · obtain ⟨φ, c, h1, h2⟩ := m.shp y
    refine ⟨(eqm (Md y)).toLinearMap ∘ₗ φ, c, (eqm (Md y)).injective.comp h1, fun o => ⟨(h2 o).1, ?_⟩⟩
    rw [LinearMap.comp_apply, (h2 o).2, map_smul]; rfl

end

section

variable {σ : Type} {E H : Finset (MvPolynomial σ ℚ)} {D : ℕ} {A G K : Type} [Fintype A] [Fintype G] [Fintype K]

/-- the sum of the forms h_j -/
def hS (D : ℕ) : EV (D + 2) := ∑ j, eh D j

theorem hS_ez : hS D ⬝ᵥ ez D = 0 := by rw [hS, sum_dotProduct]; exact Finset.sum_eq_zero fun j _ => eh_ez j

/-- s becomes s + n (h_0 + .. + h_D) -/
def shE (D : ℕ) (n : ℝ) : EV (D + 2) ≃ₗ[ℝ] EV (D + 2) where
  toFun z := z + (n * (hS D ⬝ᵥ z)) • ez D
  map_add' a b := by simp only [dotProduct_add, mul_add, add_smul]; abel
  map_smul' c a := by simp only [dotProduct_smul, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]; congr 2; ring
  invFun z := z - (n * (hS D ⬝ᵥ z)) • ez D
  left_inv z := by simp only [dotProduct_add, dotProduct_smul, hS_ez, smul_zero, add_zero]; abel
  right_inv z := by simp only [dotProduct_sub, dotProduct_smul, hS_ez, smul_zero, sub_zero]; abel

theorem shE_app (n : ℝ) (z : EV (D + 2)) : shE D n z = z + (n * (hS D ⬝ᵥ z)) • ez D := rfl

/-- the forms after the shear -/
def shF (D : ℕ) (n : ℝ) (l : EV (D + 2)) : EV (D + 2) := l - (n * (l ⬝ᵥ ez D)) • hS D

theorem sh_dot (n : ℝ) (l z : EV (D + 2)) : shF D n l ⬝ᵥ shE D n z = l ⬝ᵥ z := by
  rw [shF, shE_app, dotProduct_add, dotProduct_smul, sub_dotProduct, sub_dotProduct, smul_dotProduct, smul_dotProduct, hS_ez]
  simp only [smul_eq_mul]; ring

theorem pol_sh {ι φ : Type} [Fintype ι] [Fintype φ] {x : ι → EV (D + 2)} {l : φ → EV (D + 2)} (P : Pol x l) (n : ℝ) : Pol (fun i => shE D n (x i)) fun f => shF D n (l f) := by
  let M := LinearMap.toMatrix' (shE D n).toLinearMap
  have hM : M.det ≠ 0 := by
    rw [LinearMap.det_toMatrix']; exact (LinearEquiv.isUnit_det' _).ne_zero
  have a : ∀ z, M *ᵥ z = shE D n z := fun z => by rw [LinearMap.toMatrix'_mulVec]; rfl
  have b : ∀ g : EV (D + 2), g ᵥ* iv M = shF D n g := fun g => by
    refine dotProduct_eq _ _ fun z => ?_
    obtain ⟨w, rfl⟩ := (shE D n).surjective z
    rw [sh_dot, ← a, iv_dot' hM]
  have := pol_tr P hM
  simpa only [a, b] using this

theorem CF.shear {t : ℝ} {xc : Basic E H → Option (A ⊕ G) → EV (D + 2)} {lc : Basic E H → Fin (D + 1) ⊕ K → EV (D + 2)} {W : Fin (D + 1) ⊕ K → A ⊕ G → Prop} (C : CF t xc lc W) {n : Basic E H → ℝ} (nr : Reg E H n) :
    CF t (fun y o => shE D (n y) (xc y o)) (fun y f => shF D (n y) (lc y f)) W := by
  have ezr : ∀ a, Reg E H fun _ => ez D a := fun a => by simp only [ez, Pi.single_apply]; split_ifs; exacts [Reg.one, Reg.zero]
  have hSr : ∀ a, Reg E H fun _ => hS D a := fun a => by
    simp only [hS, Finset.sum_apply]; exact Reg.sum _ fun j => by simp only [eh, Pi.single_apply]; split_ifs; exacts [Reg.one, Reg.zero]
  refine ⟨fun y => ⟨pol_sh (C.cor y).pol _, ?_, fun j => ?_, fun k => ?_⟩, fun y f v => by rw [sh_dot]; exact C.tab y f v, fun v a => ?_, fun f a => ?_, C.P1, C.con, C.bri, fun y a z h => ?_, C.P4k, C.P4h⟩
  · rw [shE_app, (C.cor y).v0, dotProduct_smul, hS_ez, smul_zero, mul_zero, zero_smul, add_zero]
  · rw [shF, (C.cor y).lh, eh_ez, mul_zero, zero_smul, sub_zero]
  · rw [sh_dot]; exact (C.cor y).k0 k
  · exact (C.xr v a).add ((nr.mul (Reg.dot hSr (C.xr v))).mul (ezr a))
  · exact (C.lr f a).sub ((nr.mul (Reg.dot (C.lr f) ezr)).mul (hSr a))
  · obtain ⟨w, rfl⟩ := (shE D (n y)).surjective z
    obtain ⟨c, hc⟩ := C.P3 y a w fun f h1 h2 => by have := h f h1 h2; rwa [sh_dot] at this
    exact ⟨c, by rw [hc, map_smul]⟩

theorem MarkC.shear {xc : Basic E H → Option (A ⊕ G) → EV (D + 2)} {W : Fin (D + 1) ⊕ K → A ⊕ G → Prop} {O : Type} {F : Basic E H → O → Fin D → ℝ} {e : O → A} (m : MarkC xc W F e) (n : Basic E H → ℝ) :
    MarkC (fun y o => shE D (n y) (xc y o)) W F e := ⟨m.inj, m.fac, fun y => by
  obtain ⟨φ, c, h1, h2⟩ := m.shp y
  exact ⟨(shE D (n y)).toLinearMap ∘ₗ φ, c, (shE D (n y)).injective.comp h1, fun o => ⟨(h2 o).1, by rw [LinearMap.comp_apply, (h2 o).2, map_smul]; rfl⟩⟩⟩

end

end PT4.Dma
