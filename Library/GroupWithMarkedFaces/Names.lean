/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.GroupWithMarkedFaces.Glue

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: a part of the proof of Lemma 3.2. Written from the Lean proof.

namesG. (1) The edges are the unordered pairs of neighbouring special corners, and G acts on them. For each q number the D + 1 facets at (1, q), and let the facet number m at (g, q) be g times the facet number m at (1, q). (2) Then the facets at (g, q) are exactly these, without repetition, and h takes the number m at (g, q) to the number m at (hg, q). (3) The names of the edges at (g, q) are the neighbours of (1, q), moved by g. The axis of an edge at v is the number of the one facet at v that does not contain the other end. (4) Number the D common facets of one edge in each orbit, and move the numbers by G. If g keeps an edge, it fixes an end, so g = 1, or it exchanges the ends. In both cases it keeps each common facet, because two facets of one orbit at one corner are equal. So the numbers are well defined. (5) If g takes an edge at v to an edge at v, the two names of the edges are equal by the same rule. (6) The other properties are read off from the table.

=== STATEMENTS
* namesG : Let G act on a table of facets and vertices whose special corners are G x Q with h(g,q) = (hg,q), such that two facets of one orbit at one corner are equal, each special corner is on D + 1 facets, at each edge exactly one facet of each end does not contain the other end, and the graph of the special corners is connected and has an edge. Then there are names of the edges and of the facets at each corner on which G acts, with all incidences, such that an element that takes an edge at a corner to an edge at the same corner keeps its name.
-/

/-! # Group with marked faces: names

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix

set_option linter.unusedSectionVars false

namespace PT4.Gf

open PT4.Dm PT4.Jc PT4.Syd

section

variable {D : ℕ} {G Q A Φ : Type} [Group G] [Fintype G] [Fintype Q] [Fintype A] [Fintype Φ] [MulAction G A] [MulAction G Φ]

theorem sh_inj (g : G) : Function.Injective (sh g : G × Q → G × Q) := fun a b h => Prod.ext (mul_left_cancel (congrArg Prod.fst h : (sh g a).1 = (sh g b).1)) (congrArg Prod.snd h : (sh g a).2 = (sh g b).2)

theorem sh_inv (g : G) (v : G × Q) : sh g (sh g⁻¹ v) = v := Prod.ext (mul_inv_cancel_left _ _) rfl

theorem sh_free {g : G} {v : G × Q} (h : sh g v = v) : g = 1 := mul_eq_right.1 (congrArg Prod.fst h)

theorem sh_base (v : G × Q) : sh v.1 ((1 : G), v.2) = v := Prod.ext (mul_one _) rfl

/-- the action on the names of the vertices -/
def av (g : G) : A ⊕ (G × Q) → A ⊕ (G × Q) := Sum.map (g • ·) (sh g)

/-- the group acts on the table; two facets of one orbit at one corner are equal -/
structure GAct (Z : Φ → A ⊕ (G × Q) → Prop) : Prop where
  zg : ∀ (g : G) f u, Z (g • f) (av g u) ↔ Z f u
  col : ∀ (g : G) f v, Z f (.inr v) → Z (g • f) (.inr v) → g • f = f

variable {Z : Φ → A ⊕ (G × Q) → Prop}

theorem GAct.zr (S : GAct Z) (g : G) (f) (v : G × Q) : Z (g • f) (.inr (sh g v)) ↔ Z f (.inr v) := S.zg g f (.inr v)

theorem GAct.edg (S : GAct Z) (g : G) {v w : G × Q} (h : Edg Z v w) : Edg Z (sh g v) (sh g w) := by
  refine ⟨fun q => h.1 (sh_inj g q), fun u hu => ?_⟩
  obtain ⟨u', rfl⟩ : ∃ u', av g u' = u := by
    rcases u with a | c
    · exact ⟨.inl (g⁻¹ • a), congrArg Sum.inl (smul_inv_smul g a)⟩
    · exact ⟨.inr (sh g⁻¹ c), congrArg Sum.inr (sh_inv g c)⟩
  rcases h.2 u' fun f a b => (S.zg g f u').1 (hu _ ((S.zr g f v).2 a) ((S.zr g f w).2 b)) with rfl | rfl
  exacts [.inl rfl, .inr rfl]

/-- THE NAMES WITH THE GROUP -/
theorem namesG (S : GAct Z) (h1 : ∀ g, Nat.card {f // Z f (.inr g)} = D + 1)
    (h2 : ∀ g g', Edg Z g g' → ∃ f1, Z f1 (.inr g) ∧ ¬ Z f1 (.inr g') ∧ ∀ f, Z f (.inr g) → f ≠ f1 → Z f (.inr g')) (h3 : ∀ u u', (∀ f, Z f u → Z f u') → u' = u)
    (h4 : ∀ g g', Relation.ReflTransGen (Edg Z) g g') (h5 : ∃ g g', Edg Z g g') :
    ∃ (L : Type) (_ : Fintype L) (_ : MulAction G L) (J : Q → Type) (_ : ∀ q, Fintype (J q)) (C : CombJ D (G × Q) Φ L A fun v => J v.2), Nonempty L ∧ (∀ v f, Z f (.inr v) ↔ ∃ m, C.Hv v m = f) ∧ (∀ f a, C.Zn f a ↔ Z f (.inl a)) ∧
      (∀ (g : G) v m, C.Hv (sh g v) m = g • C.Hv v m) ∧ (∀ (g : G) (v : G × Q) (j : J v.2), C.ed (sh g v) j = g • C.ed v j) ∧ (∀ (g : G) (l : L) i, C.tri (g • l) i = g • C.tri l i) ∧ (∀ (g : G) (v : G × Q) (a b : J v.2), g • C.ed v a = C.ed v b → a = b) ∧
      (∀ (g : G) (v : G × Q) m m', g • C.Hv v m = C.Hv v m' → m = m') ∧ ∀ l, Edg Z (C.e0 l) (C.e1 l) := by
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
    rw [smL, he l, Sym2.map_mk, Sym2.eq_iff] at h
    rcases h with ⟨a, -⟩ | ⟨a, -⟩
    · rw [sh_free a, one_smul]
    · exact S.col g f (e1 l) hf.2 (by rw [← a]; exact (S.zr g f _).2 hf.1)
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
      at0 := fun l => ?_, at1 := fun l => ?_, only := only, inj := fun v w h => ?_, ne := fun l => (hE l).1, bz := fun l b => ?_, bv := fun v b => ?_, fi := fun b b' h => ?_, con := fun v w => ?_ }, ?_, HvS, fun f a => Iff.rfl, fun g v m => ?_, fun g v j => ?_, triG, fun g v a b h => ?_, fun g v m m' h => ?_, hE⟩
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
    rw [smL, ed1, ed1, Sym2.map_mk, Sym2.eq_iff] at h
    rcases h with ⟨k1, k2⟩ | ⟨k1, k2⟩
    · rw [sh_free k1, show ∀ v : G × Q, sh (1 : G) v = v from fun v => Prod.ext (one_mul _) rfl] at k2; exact oti v _ _ k2
    · have := (otE v a).2 (.inr (ot v b)) fun f b1 b2 => by
        have b3 : Z (g • f) (.inr v) := by rw [← k2]; exact (S.zr g f _).2 b2
        rw [← S.col g f v b1 b3, ← k1]; exact (S.zr g f _).2 b1
      rcases this with k | k
      · exact absurd (Sum.inr.inj k).symm (otE v b).1
      · exact (oti v _ _ (Sum.inr.inj k)).symm
  · refine Hvi v ((S.col g _ v (HvZ v m) ?_).symm.trans h)
    have h : g • Hv v m = Hv v m' := h
    rw [h]; exact HvZ v m'

end

end PT4.Gf
