/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.GroupWithMarkedFaces.Prism
public import Library.FacesAnyDim.Exact

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: a part of the proof of Lemma 3.2. Written from the Lean proof.

good_corner. (1) If all neighbours of a special corner o are special and the special corners other than o are connected, a linear change of coordinates makes the forms at o the coordinate forms. The marked facets stay (cf_at). (2) The prism over a simplex has this form at the corner (bottom, 0), and its other vertices are connected for D >= 2 (p_cf). (3) Glue the prism to the family at a simple corner of each. Edges of the two parts and edges across the glueing stay edges. (4) In the part of the prism take o = (top, 1). Its neighbours are (bottom, 1) and the (top, m) with m not 1. They are special, and none of them is the glued corner. (5) Without o each (top, m) is joined to (top, 0), and (bottom, 1) is joined to (top, 0) through (bottom, 2) and (top, 2). The corner (top, 0) has an edge to the other part, which is connected. (6) Apply (1) to o.

=== STATEMENTS
* good_corner : For D >= 2 each open family of polytopes with marked facets can be changed, with the same marked facets, such that it has a simple corner o whose forms are the coordinate forms, all D + 1 neighbours of o are special, and the special corners other than o are connected.
-/

/-! # Group with marked faces: corner

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Gf

export PT4.Pa (iv)

open PT4.Dm PT4.Fp PT4.Jc PT4.Dd PT4.Dma

open PT4Fin (Eh hom)

open PT4.Pa (iv_mul mul_iv eqm eqm_apply eqm_symm)

open PT4.Fa (Reg.one Reg.zero Reg.dot Reg.inv Reg.iv)

variable {σ : Type} {E H : Finset (MvPolynomial σ ℚ)} {D : ℕ}

/-- in each direction the next vertex of the corner is a vertex of G -/
def Bri {A G K : Type} (W : Fin (D + 1) ⊕ K → A ⊕ G → Prop) : Prop := ∀ m, ∃ g1, (∀ m', W (.inl m') (.inr g1) ↔ m' ≠ m) ∧ ∀ u, (∀ m', m' ≠ m → W (.inl m') u) → u = .inr g1

section

variable {A G Φ : Type} [Fintype A] [Fintype G] [Fintype Φ] {x : Basic E H → A ⊕ G → EV (D + 2)} {l : Basic E H → Φ → EV (D + 2)} {Z : Φ → A ⊕ G → Prop}

set_option maxHeartbeats 800000 in
/-- THE FORM OF A CHOSEN CORNER g0 whose neighbours are all in G and that does not cut the graph (compare the `cf_of`, which chooses the corner itself) -/
theorem cf_at (hne : (Basic E H).Nonempty) (T : TopFam E H x l Z) (Q : P4 Z) {t : ℚ} (t0 : (t : ℝ) ≠ 0) (g0 : G) (nb : ∀ f, Z f (.inr g0) → ∃ g1, Edg Z g0 g1 ∧ ¬ Z f (.inr g1))
    (hcon : ∀ a b : {g // g ≠ g0}, Relation.ReflTransGen (fun a b : {g // g ≠ g0} => Edg Z a.1 b.1) a b) :
    ∃ (G0 K : Type) (_ : Fintype G0) (_ : Fintype K) (xc : Basic E H → Option (A ⊕ G0) → EV (D + 2)) (lc : Basic E H → Fin (D + 1) ⊕ K → EV (D + 2)) (W : Fin (D + 1) ⊕ K → A ⊕ G0 → Prop),
      CF (t : ℝ) xc lc W ∧ Bri W ∧ ∀ (O : Type) (F : Basic E H → O → Fin D → ℝ) (e : O → A), Mark x Z F e → MarkC xc W F e := by
  classical
  let y0 : Basic E H := ⟨_, hne.some_mem⟩
  have fac : ∀ g1, Edg Z g0 g1 → ∀ f1, Z f1 (.inr g0) → ¬ Z f1 (.inr g1) → ∀ f, Z f (.inr g0) → f ≠ f1 → Z f (.inr g1) := fun g1 h01 f1 b1 b2 => by
    obtain ⟨f2, a1, a2, a3⟩ := edge_facets (T.pol y0) (g := .inr g0) (g' := .inr g1) (by simp only [T.tab]; exact T.P1 g0) (fun k => h01.1 (Sum.inr.inj k)) (by simp only [T.tab]; exact h01.2)
    simp only [T.tab, ne_eq] at a1 a2 a3
    have : f1 = f2 := by by_contra q; exact b2 (a3 f1 b1 q)
    rw [this]; exact a3
  have : Finite {f // Z f (.inr g0)} := Finite.of_fintype _
  let En : Fin (D + 1) ≃ {f // Z f (.inr g0)} := (Finite.equivFinOfCardEq (T.P1 g0)).symm
  let G0 : Type := {g // g ≠ g0}
  let K : Type := {f // ¬ Z f (.inr g0)}
  let eF : Fin (D + 1) ⊕ K ≃ Φ := (Equiv.sumCongr En (Equiv.refl K)).trans (Equiv.sumCompl fun f => Z f (.inr g0))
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
  have br : Bri W := fun m => by
    obtain ⟨g1, h01, h2⟩ := nb (En m).1 (En m).2
    refine ⟨⟨g1, h01.1.symm⟩, fun m' => ⟨fun h q => h2 (by rw [q] at h; exact h), fun h => fac g1 h01 _ (En m).2 h2 _ (En m').2 fun q => h (En.injective (Subtype.ext q))⟩, fun u hu => ?_⟩
    rcases h01.2 (j u) fun f b1 b2 => by
        have := hu (En.symm ⟨f, b1⟩) fun q => h2 (by rw [← q, En.apply_symm_apply]; exact b2)
        change Z (En (En.symm ⟨f, b1⟩)).1 (j u) at this
        rwa [En.apply_symm_apply] at this with q | q
    · exact absurd q (j0 u)
    · exact ji q
  refine ⟨G0, K, inferInstance, inferInstance, xc, lc, W, ⟨fun y => ⟨pol_rn (pol_tr (T.pol y) (Md y)) eV eF, ?_, fun m => ?_, fun k => ?_⟩, fun y f v => by rw [dt, T.tab]; rfl, fun v a => Reg.dot (fun b => Mr a b) (T.xr _), fun f a => Reg.dot (T.lr _) fun b => Reg.iv Mr Md b a,
    fun g => ?_, fun a b => ?_, br 0, fun y a z h => ?_, fun k g h => ?_, fun m => ?_⟩, br, fun O F e m => ⟨m.inj, ?_, fun y => ?_⟩⟩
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

variable {A G K A' G' K' : Type} [Fintype A] [Fintype G] [Fintype K] [Fintype A'] [Fintype G'] [Fintype K'] {W : Fin (D + 1) ⊕ K → A ⊕ G → Prop} {W' : Fin (D + 1) ⊕ K' → A' ⊕ G' → Prop}

/-- the edges of the two parts stay edges of the sum -/
theorem sEl {g g' : G} (h : Eg W g g') : Edg (fun f u => sW W W' f (Dma.cm A A' G G' u)) (.inl g) (.inl g') := by
  obtain ⟨a, b, k, k1, k2⟩ := h
  refine ⟨fun q => a (Sum.inl.inj q), fun u hu => ?_⟩
  rcases hv : Dma.cm A A' G G' u with v | v
  · rcases b v fun f f1 f2 => by have := hu (Sum.map id Sum.inl f) ((sW_l _ _).2 f1) ((sW_l _ _).2 f2); change sW W W' _ (Dma.cm A A' G G' u) at this; rw [hv] at this; exact (sW_l _ _).1 this with q | q
    · exact .inl (cm_l (by rw [hv, q]))
    · exact .inr (cm_l (by rw [hv, q]))
  · have := hu (.inr (.inl k)) k1 k2; change sW W W' _ (Dma.cm A A' G G' u) at this; rw [hv] at this; exact this.elim

theorem sEr {g g' : G'} (h : Eg W' g g') : Edg (fun f u => sW W W' f (Dma.cm A A' G G' u)) (.inr g) (.inr g') := by
  obtain ⟨a, b, k, k1, k2⟩ := h
  refine ⟨fun q => a (Sum.inr.inj q), fun u hu => ?_⟩
  rcases hv : Dma.cm A A' G G' u with v | v
  · have := hu (.inr (.inr k)) k1 k2; change sW W W' _ (Dma.cm A A' G G' u) at this; rw [hv] at this; exact this.elim
  · rcases b v fun f f1 f2 => by have := hu (Sum.map id Sum.inr f) ((sW_r _ _).2 f1) ((sW_r _ _).2 f2); change sW W W' _ (Dma.cm A A' G G' u) at this; rw [hv] at this; exact (sW_r _ _).1 this with q | q
    · exact .inl (cm_r (by rw [hv, q]))
    · exact .inr (cm_r (by rw [hv, q]))

theorem sEb {g1 : G} {g2 : G'} (b1 : ∀ m, W (.inl m) (.inr g1) ↔ m ≠ 0) (b2 : ∀ u, (∀ m, m ≠ 0 → W (.inl m) u) → u = .inr g1) (b3 : ∀ m, W' (.inl m) (.inr g2) ↔ m ≠ 0) (b4 : ∀ u, (∀ m, m ≠ 0 → W' (.inl m) u) → u = .inr g2) :
    Edg (fun f u => sW W W' f (Dma.cm A A' G G' u)) (.inl g1) (.inr g2) := ⟨Sum.inl_ne_inr, fun u hu => by
  have k : ∀ m : Fin (D + 1), m ≠ 0 → sW W W' (.inl m) (Dma.cm A A' G G' u) := fun m hm => hu (.inl m) ((b1 m).2 hm) ((b3 m).2 hm)
  rcases hv : Dma.cm A A' G G' u with v | v
  · rw [hv] at k; exact .inl (cm_l (by rw [hv, b2 v k]))
  · rw [hv] at k; exact .inr (cm_r (by rw [hv, b4 v k]))⟩

end

/-- the vertices of the prism without the corner (false, 0) -/
abbrev PG (D : ℕ) : Type := {p : Bool × Fin (D + 1) // p ≠ (false, 0)}

/-- the prism in the coordinates of the corner (false, 0) -/
noncomputable def pX : Option (Empty ⊕ PG D) → EV (D + 2) := fun o => o.elim (pV (false, 0)) fun v => v.elim Empty.elim fun g => pV g.1

def pW : Fin (D + 1) ⊕ Bool → Empty ⊕ PG D → Prop := fun f v => v.elim Empty.elim fun g => pZ f g.1

theorem p_eg {p q : PG D} (h : p.1 ≠ q.1) (h2 : p.1.1 = q.1.1 ∨ p.1.2 = q.1.2) (k : (p.1.1 = true ∧ q.1.1 = true) ∨ p.1.2 ≠ 0 ∧ q.1.2 ≠ 0) : Eg (pW (D := D)) p q := by
  refine ⟨fun e => h (congrArg Subtype.val e), fun u hu => ?_, ?_⟩
  · rcases u with e | u
    · exact e.elim
    have key : ∀ f, pZ f p.1 → pZ f q.1 → pZ f u.1 := hu
    have kT : u.1.2 = p.1.2 ∨ u.1.2 = q.1.2 := by
      by_contra c; push Not at c
      exact (pZ_T _ _).1 (key (pT u.1.2) ((pZ_T _ _).2 (Ne.symm c.1)) ((pZ_T _ _).2 (Ne.symm c.2))) rfl
    have goal : u.1 = p.1 ∨ u.1 = q.1 := by
      rcases h2 with e | e
      · have kB : u.1.1 = p.1.1 := (pZ_B _ _).1 (key (pB p.1.1) ((pZ_B _ _).2 rfl) ((pZ_B _ _).2 e.symm))
        rcases kT with a | a
        · exact .inl (Prod.ext kB a)
        · exact .inr (Prod.ext (kB.trans e) a)
      · have a : u.1.2 = p.1.2 := by rcases kT with a | a; exacts [a, a.trans e.symm]
        have ne : p.1.1 ≠ q.1.1 := fun c => h (Prod.ext c e)
        have : u.1.1 = p.1.1 ∨ u.1.1 = q.1.1 := by revert ne; cases u.1.1 <;> cases p.1.1 <;> cases q.1.1 <;> simp
        rcases this with b | b
        · exact .inl (Prod.ext b a)
        · exact .inr (Prod.ext b (a.trans e))
    rcases goal with g | g
    · exact .inl (congrArg Sum.inr (Subtype.ext g))
    · exact .inr (congrArg Sum.inr (Subtype.ext g))
  · rcases k with ⟨a, b⟩ | ⟨a, b⟩
    · exact ⟨false, a, b⟩
    · exact ⟨true, a, b⟩

theorem eg_symm {A G K : Type} {W : Fin (D + 1) ⊕ K → A ⊕ G → Prop} {g g' : G} (h : Eg W g g') : Eg W g' g := ⟨h.1.symm, fun u hu => (h.2.1 u fun f a b => hu f b a).symm, by obtain ⟨k, a, b⟩ := h.2.2; exact ⟨k, b, a⟩⟩

/-- THE PRISM IN THE COORDINATES OF A CORNER -/
theorem p_cf (hD : 2 ≤ D) : CF (E := E) (H := H) 1 (fun _ => pX (D := D)) (fun _ => pL) pW := by
  classical
  have nt : Nontrivial (Fin (D + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
  let eV : Option (Empty ⊕ PG D) ≃ Bool × Fin (D + 1) := Equiv.ofBijective (fun o => o.elim (false, 0) fun v => v.elim Empty.elim fun g => g.1) ⟨by
    rintro (_ | (e | v)) (_ | (e | w)) h
    · rfl
    · exact e.elim
    · exact absurd h.symm w.2
    · exact e.elim
    · exact e.elim
    · exact e.elim
    · exact absurd h v.2
    · exact e.elim
    · exact congrArg some (congrArg Sum.inr (Subtype.ext h)), by
    intro p
    by_cases h : p = (false, 0)
    · exact ⟨none, h.symm⟩
    · exact ⟨some (.inr ⟨p, h⟩), rfl⟩⟩
  have eVx : (pX : Option (Empty ⊕ PG D) → EV (D + 2)) = fun o => pV (eV o) := by
    funext o; rcases o with _ | (e | g)
    · rfl
    · exact e.elim
    · rfl
  have ezr : ∀ a, Reg E H fun _ => ez D a := fun a => by simp only [ez, Pi.single_apply]; split_ifs; exacts [Reg.one, Reg.zero]
  have ehr : ∀ (m : Fin (D + 1)) a, Reg E H fun _ => eh D m a := fun m a => by simp only [eh, Pi.single_apply]; split_ifs; exacts [Reg.one, Reg.zero]
  let hub : PG D := ⟨(true, 0), by simp⟩
  have up : ∀ g : PG D, Relation.ReflTransGen (Eg pW) g hub := fun g => by
    obtain ⟨⟨β, i⟩, hg⟩ := g
    have top : ∀ i, Relation.ReflTransGen (Eg (pW (D := D))) ⟨(true, i), by simp⟩ hub := fun i => by
      by_cases h : i = 0
      · subst h; exact .refl
      · exact .single (p_eg (by simp [hub, h]) (.inl rfl) (.inl ⟨rfl, rfl⟩))
    cases β
    · have i0 : i ≠ 0 := fun h => hg (by rw [h])
      exact .head (p_eg (q := ⟨(true, i), by simp⟩) (by simp) (.inr rfl) (.inr ⟨i0, i0⟩)) (top i)
    · exact top i
  refine ⟨fun _ => ⟨?_, ?_, fun j => rfl, fun k => ?_⟩, fun _ f v => ?_, fun v a => ?_, fun f a => ?_, fun g => ?_, fun g g' => ?_, ⟨hub, fun m => ?_, fun u hu => ?_⟩, fun _ a => a.elim, fun k g h => ?_, fun m => ?_⟩
  · rw [eVx]; exact pol_rn (p_pol (by omega)) eV (Equiv.refl _)
  · funext i
    refine Fin.lastCases ?_ (fun m => ?_) i
    · simp [pX, pV, ez]
    · by_cases h : m = 0
      · simp [pX, pV, ez, h, Fin.castSucc_ne_last]
      · simp [pX, pV, ez, h, Fin.castSucc_ne_last]
  · show 0 < pL (.inr k) ⬝ᵥ pV (false, 0)
    rcases p_val (.inr k) ((false, 0) : Bool × Fin (D + 1)) with ⟨-, h⟩ | ⟨h, -⟩
    · cases k <;> simp [pZ] at h
    · rw [h]; exact one_pos
  · rcases v with e | g
    · exact e.elim
    · exact p_tab f g.1
  · have : ∀ p : Bool × Fin (D + 1), Reg E H fun _ => pV p a := fun p => by
      refine Fin.lastCases ?_ (fun m => ?_) a
      · simp only [pV, Fin.snoc_last]; exact Reg.one
      · simp only [pV, Fin.snoc_castSucc]; split_ifs <;> first | exact Reg.one | exact Reg.zero
    rw [eVx]; exact this _
  · rcases f with m | (_ | _)
    · exact ehr m a
    · exact (ezr a).sub (ehr 0 a)
    · refine (ezr a).sub ?_
      simp only [Finset.sum_apply]
      exact Reg.sum _ fun m => by split_ifs; exacts [Reg.zero, ehr m a]
  · have e : {f // pW f (.inr g)} ≃ Fin (D + 1) := (Equiv.ofBijective (fun m => (⟨pH g.1 m, (pHs _ _).2 ⟨m, rfl⟩⟩ : {f // pW f (.inr g)})) ⟨fun m m' q => pHi _ (congrArg Subtype.val q), by
      rintro ⟨f, hf⟩
      obtain ⟨m, hm⟩ := (pHs _ _).1 hf; exact ⟨m, Subtype.ext hm⟩⟩).symm
    rw [Nat.card_congr e]; simp
  · refine (up g).trans ?_
    have : Relation.ReflTransGen (Function.swap (Eg (pW (D := D)))) hub g' := Relation.reflTransGen_swap.2 (up g')
    exact Relation.ReflTransGen.mono (fun a b h => eg_symm h) _ _ this
  · show pZ (.inl m) (true, 0) ↔ m ≠ 0
    unfold pZ; by_cases h : m = 0
    · simp [h]
    · simp [h, Ne.symm h]
  · rcases u with e | g
    · exact e.elim
    have : g.1.2 = 0 := by
      by_contra c; have := hu g.1.2 c
      exact (pZ_l c g.1).1 this rfl
    refine congrArg Sum.inr (Subtype.ext (Prod.ext ?_ this))
    show g.1.1 = true
    rcases h : g.1.1
    · exact absurd (Prod.ext h this) g.2
    · rfl
  · obtain ⟨⟨β, i⟩, hg⟩ := g
    rcases k with _ | _
    · have h : β = true := h
      obtain ⟨i', hi⟩ := exists_ne i
      exact ⟨⟨(true, i'), by simp⟩, fun q => hi (congrArg (fun p : PG D => p.1.2) q), rfl⟩
    · have h : i ≠ 0 := h
      exact ⟨⟨(!β, i), by simp [h]⟩, fun q => by have := congrArg (fun p : PG D => p.1.1) q; simp at this, h⟩
  · by_cases h : m = 0
    · obtain ⟨i, hi⟩ := exists_ne (0 : Fin (D + 1))
      subst h; exact ⟨⟨(false, i), by simp [hi]⟩, (pZ_0 _).2 rfl⟩
    · exact ⟨hub, (pZ_l h _).2 (Ne.symm h)⟩

/-- THE BLOCK WITH A GOOD CORNER: an open family with marked facets, summed with a prism -/
theorem good_corner (hD : 2 ≤ D) (hne : (Basic E H).Nonempty) {A G Φ : Type} [Fintype A] [Fintype G] [Fintype Φ] {x : Basic E H → A ⊕ G → EV (D + 2)} {l : Basic E H → Φ → EV (D + 2)} {Z : Φ → A ⊕ G → Prop} (T : TopFam E H x l Z) (Q : P4 Z) :
    ∃ (G0 K : Type) (_ : Fintype G0) (_ : Fintype K) (xc : Basic E H → Option ((Empty ⊕ A) ⊕ G0) → EV (D + 2)) (lc : Basic E H → Fin (D + 1) ⊕ K → EV (D + 2)) (W : Fin (D + 1) ⊕ K → (Empty ⊕ A) ⊕ G0 → Prop),
      CF (-1) xc lc W ∧ Bri W ∧ ∀ (O : Type) (F : Basic E H → O → Fin D → ℝ) (e : O → A), Mark x Z F e → MarkC xc W F (Sum.inr ∘ e) := by
  classical
  obtain ⟨G0', K', _, _, xc', lc', W', C', mC'⟩ := cf_of hne T Q (t := -1) (by norm_num)
  have C' : CF (-1) xc' lc' W' := by simpa using C'
  have C := p_cf (E := E) (H := H) hD
  have ezr : ∀ a, Reg E H fun _ => ez D a := fun a => by simp only [ez, Pi.single_apply]; split_ifs; exacts [Reg.one, Reg.zero]
  have hSr : ∀ a, Reg E H fun _ => hS D a := fun a => by
    simp only [hS, Finset.sum_apply]; exact Reg.sum _ fun j => by simp only [eh, Pi.single_apply]; split_ifs; exacts [Reg.one, Reg.zero]
  have p1 : ∀ (y : Basic E H) k, 0 < pL (D := D) (.inr k) ⬝ᵥ ez D := fun y k => by have := (C.cor y).k0 k; rwa [(C.cor y).v0, one_smul] at this
  have p2 : ∀ y k, 0 < -(lc' y (.inr k) ⬝ᵥ ez D) := fun y k => by have := (C'.cor y).k0 k; rwa [(C'.cor y).v0, neg_smul, one_smul, dotProduct_neg] at this
  obtain ⟨n, nr, hn⟩ := Dma.big (E := E) (H := H) (ι := (Bool × (A ⊕ G0')) ⊕ (K' × (Empty ⊕ PG D)))
    (a := Sum.elim (fun p y => pL (.inr p.1) ⬝ᵥ xc' y (some p.2)) fun p y => lc' y (.inr p.1) ⬝ᵥ pX (some p.2))
    (b := Sum.elim (fun p y => (hS D ⬝ᵥ xc' y (some p.2)) * (pL (.inr p.1) ⬝ᵥ ez D)) fun p y => (-(lc' y (.inr p.1) ⬝ᵥ ez D)) * (hS D ⬝ᵥ pX (some p.2)))
    (by rintro (p | p); exacts [Reg.dot (C.lr _) (C'.xr _), Reg.dot (C'.lr _) (C.xr _)])
    (by rintro (p | p); exacts [(Reg.dot hSr (C'.xr _)).mul (Reg.dot (C.lr _) ezr), (Reg.neg (Reg.dot (C'.lr _) ezr)).mul (Reg.dot hSr (C.xr _))])
    (by rintro (p | p) y; exacts [mul_pos ((C'.cor y).sumpos _) (p1 y _), mul_pos (p2 y _) ((C.cor y).sumpos _)])
  obtain ⟨R1, R2⟩ := sum_cf (by omega) C (C'.shear nr) (fun y k v => by
      have := hn (.inl (k, v)) y
      simp only [Sum.elim_inl] at this
      rw [shE_app, dotProduct_add, dotProduct_smul, smul_eq_mul]; linarith) fun y k v => by
      have := hn (.inr (k, v)) y
      simp only [Sum.elim_inr] at this
      rw [shF, sub_dotProduct, smul_dotProduct, smul_eq_mul]; linarith
  -- the corner (true, 1) of the prism
  have i10 : (⟨1, by omega⟩ : Fin (D + 1)) ≠ 0 := fun h => by have := congrArg Fin.val h; simp at this
  have i20 : (⟨2, by omega⟩ : Fin (D + 1)) ≠ 0 := fun h => by have := congrArg Fin.val h; simp at this
  have i12 : (⟨1, by omega⟩ : Fin (D + 1)) ≠ ⟨2, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this
  let b0 : PG D := ⟨(true, ⟨1, by omega⟩), by simp⟩
  let hub : PG D := ⟨(true, 0), by simp⟩
  obtain ⟨g2, b3, b4⟩ := C'.bri
  have hb0 : hub ≠ b0 := fun h => i10 (congrArg (fun p : PG D => p.1.2) h).symm
  have eB : Edg (fun f u => sW (pW (D := D)) W' f (Dma.cm Empty A (PG D) G0' u)) (.inl hub) (.inr g2) := by
    refine sEb (fun m => ?_) (fun u hu => ?_) b3 b4
    · show pZ (.inl m) (true, 0) ↔ m ≠ 0
      unfold pZ; by_cases h : m = 0
      · simp [h]
      · simp [h, Ne.symm h]
    · rcases u with e | g
      · exact e.elim
      have : g.1.2 = 0 := by
        by_contra c; have := hu g.1.2 c
        exact (pZ_l c g.1).1 this rfl
      refine congrArg Sum.inr (Subtype.ext (Prod.ext ?_ this))
      show g.1.1 = true
      rcases h : g.1.1
      · exact absurd (Prod.ext h this) g.2
      · rfl
  obtain ⟨G2, K2, i1, i2, xc, lc, W, c1, c2, c3⟩ := cf_at hne R1 R2 (t := -1) (by norm_num) (.inl b0) (fun f hf => by
      rcases f with m | (k | k)
      · have hf : pZ (.inl m) b0.1 := hf
        have m0 : m ≠ 0 := fun h => by subst h; unfold pZ at hf; simp [b0] at hf
        have m1 : (⟨1, by omega⟩ : Fin (D + 1)) ≠ m := (pZ_l m0 _).1 hf
        refine ⟨.inl ⟨(true, m), by simp⟩, sEl (p_eg (fun q => m1 (congrArg Prod.snd q)) (.inl rfl) (.inl ⟨rfl, rfl⟩)), fun h => ?_⟩
        have h : pZ (.inl m) (true, m) := h
        exact (pZ_l m0 _).1 h rfl
      · rcases k with _ | _
        · refine ⟨.inl ⟨(false, ⟨1, by omega⟩), by simpa using i10⟩, sEl (p_eg (by simp [b0]) (.inr rfl) (.inr ⟨i10, i10⟩)), fun h => ?_⟩
          have h : (false : Bool) = true := h
          exact absurd h (by simp)
        · exact ⟨.inl hub, sEl (p_eg (fun q => i10 (congrArg Prod.snd q)) (.inl rfl) (.inl ⟨rfl, rfl⟩)), fun h => h rfl⟩
      · exact hf.elim) (by
      -- all other vertices of G reach the hub
      have up : ∀ a : {g : PG D ⊕ G0' // g ≠ .inl b0}, Relation.ReflTransGen (fun a b : {g : PG D ⊕ G0' // g ≠ .inl b0} => Edg (fun f u => sW (pW (D := D)) W' f (Dma.cm Empty A (PG D) G0' u)) a.1 b.1) a ⟨.inl hub, fun h => hb0 (Sum.inl.inj h)⟩ := by
        have top : ∀ i (h : (Sum.inl ⟨(true, i), by simp⟩ : PG D ⊕ G0') ≠ .inl b0), Relation.ReflTransGen (fun a b : {g : PG D ⊕ G0' // g ≠ .inl b0} => Edg (fun f u => sW (pW (D := D)) W' f (Dma.cm Empty A (PG D) G0' u)) a.1 b.1) ⟨.inl ⟨(true, i), by simp⟩, h⟩ ⟨.inl hub, fun h => hb0 (Sum.inl.inj h)⟩ := fun i h => by
          by_cases k : i = 0
          · subst k; exact .refl
          · exact .single (sEl (p_eg (fun q => k (congrArg Prod.snd q)) (.inl rfl) (.inl ⟨rfl, rfl⟩)))
        have t2 : ∀ i, i ≠ ⟨1, by omega⟩ → (Sum.inl ⟨(true, i), by simp⟩ : PG D ⊕ G0') ≠ .inl b0 := fun i hi h => hi (congrArg (fun p : PG D => p.1.2) (Sum.inl.inj h))
        have lo : ∀ i (i0 : i ≠ 0), i ≠ ⟨1, by omega⟩ → ∀ h, Relation.ReflTransGen (fun a b : {g : PG D ⊕ G0' // g ≠ .inl b0} => Edg (fun f u => sW (pW (D := D)) W' f (Dma.cm Empty A (PG D) G0' u)) a.1 b.1) ⟨.inl ⟨(false, i), by simp [i0]⟩, h⟩ ⟨.inl hub, fun h => hb0 (Sum.inl.inj h)⟩ := fun i i0 i1 h =>
          .head (b := ⟨.inl ⟨(true, i), by simp⟩, t2 i i1⟩) (sEl (p_eg (p := ⟨(false, i), by simp [i0]⟩) (q := ⟨(true, i), by simp⟩) (fun q => absurd (congrArg Prod.fst q) (by simp)) (.inr rfl) (.inr ⟨i0, i0⟩))) (top i _)
        rintro ⟨⟨⟨β, i⟩, hg⟩ | g, h⟩
        · cases β
          · have i0 : i ≠ 0 := fun k => hg (by rw [k])
            by_cases i1 : i = ⟨1, by omega⟩
            · subst i1
              exact .head (b := ⟨.inl ⟨(false, ⟨2, by omega⟩), by simpa using i20⟩, fun h => absurd (congrArg (fun p : PG D => p.1.1) (Sum.inl.inj h)) (by simp [b0])⟩) (sEl (p_eg (p := ⟨(false, ⟨1, by omega⟩), hg⟩) (q := ⟨(false, ⟨2, by omega⟩), by simpa using i20⟩) (fun q => i12 (congrArg Prod.snd q)) (.inl rfl) (.inr ⟨i10, i20⟩))) (lo _ i20 i12.symm _)
            · exact lo i i0 i1 _
          · exact top i h
        · have r1 : Relation.ReflTransGen (fun a b : {g : PG D ⊕ G0' // g ≠ .inl b0} => Edg (fun f u => sW (pW (D := D)) W' f (Dma.cm Empty A (PG D) G0' u)) a.1 b.1) ⟨.inr g, h⟩ ⟨.inr g2, Sum.inr_ne_inl⟩ :=
            Relation.ReflTransGen.lift (fun g => (⟨.inr g, Sum.inr_ne_inl⟩ : {g : PG D ⊕ G0' // g ≠ .inl b0})) (fun _ _ h => sEr h) _ _ (C'.con g g2)
          exact r1.tail (edg_symm' eB)
      intro a b
      refine (up a).trans ?_
      have := Relation.reflTransGen_swap.2 (up b)
      exact Relation.ReflTransGen.mono (fun a b h => edg_symm' h) _ _ this)
  have c1 : CF (-1) xc lc W := by simpa using c1
  refine ⟨G2, K2, i1, i2, xc, lc, W, c1, c2, fun O F e m => c3 O F _ ?_⟩
  have m := (mC' O F e m).shear n
  obtain ⟨k, hk⟩ := m.fac
  refine ⟨Sum.inr_injective.comp m.inj, ⟨.inr (.inr k), fun u => ?_⟩, m.shp⟩
  show sW _ W' _ _ ↔ _
  rcases hv : Dma.cm Empty A (PG D) G0' u with v | v
  · exact iff_of_false id (by rintro ⟨o, h⟩; rw [h] at hv; exact Sum.inr_ne_inl hv)
  · refine (hk v).trans (exists_congr fun o => ⟨fun h => (Dma.cm Empty A (PG D) G0').injective (by rw [hv, h]; rfl), fun h => ?_⟩)
    rw [h] at hv; exact (Sum.inr.inj hv).symm

end PT4.Gf
