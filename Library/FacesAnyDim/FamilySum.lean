/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacesAnyDim.CornerForm

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The sum of two open families.
`cf_of` gives the two forms. By the shear of the second one with n(y) the finitely many conditions are a(y) + n(y) b(y) > 0 with a, b regular and b > 0; `fam_low` gives a regular number r < b/(1 + a^2), and n = 1/r serves. At each y the sum is a polytope (`pol_sum`). Table: a vertex of P is on the same forms as in P and on no other form of P'. (P1), (P3) are read from P and from P'. (P4) A form h_j has a vertex of G and one of G'; for a form of P use (P4) of P. (P2) An edge of P that stays has a common facet p_k, no vertex of P' is on it; the edge between the neighbours g1, g1' of the two corners: they have in common exactly h_1, .., h_D, and no other vertex is on all of these.

Notes on the statements. Every y in S, one table, one n regular over Q; no compactness. No cited theorem.

=== STATEMENTS
* sum_cf, sum_top : The sum of two open families.
* big : One regular number for finitely many conditions
-/

/-! # Faces any dim: family sum

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PT4.Dma

open PT4.Dm PT4.Fp PT4.Jc PT4.Dd

open PT4Fin (Eh hom)

open PT4.Fa (fam_low Reg.one Reg.zero Reg.dot Reg.inv Reg.iv)

section

variable {σ : Type} {E H : Finset (MvPolynomial σ ℚ)} {D : ℕ}

/-- one regular number for finitely many conditions -/
theorem big {ι : Type} [Finite ι] {a b : ι → Basic E H → ℝ} (ar : ∀ i, Reg E H (a i)) (br : ∀ i, Reg E H (b i)) (b0 : ∀ i y, 0 < b i y) : ∃ n : Basic E H → ℝ, Reg E H n ∧ ∀ i y, 0 < a i y + n y * b i y := by
  have q : ∀ i y, 0 < 1 + a i y * a i y := fun i y => by nlinarith [mul_self_nonneg (a i y)]
  obtain ⟨r, rr, hr⟩ := fam_low (fun i y => b i y / (1 + a i y * a i y)) (fun i => (br i).div (Reg.one.add ((ar i).mul (ar i))) fun y => (q i y).ne') fun i y => div_pos (b0 i y) (q i y)
  refine ⟨fun y => (r y)⁻¹, Reg.inv rr fun y => (hr y).1.ne', fun i y => ?_⟩
  have r0 := (hr y).1
  have h := (hr y).2.2 i
  rw [lt_div_iff₀ (q i y)] at h
  have h2 : 1 + a i y * a i y < (r y)⁻¹ * b i y := by rw [inv_mul_eq_div, lt_div_iff₀ r0]; linarith
  nlinarith [mul_self_nonneg (a i y + 1)]

variable {A G K A' G' K' : Type} [Fintype A] [Fintype G] [Fintype K] [Fintype A'] [Fintype G'] [Fintype K']

/-- the table of the sum -/
def sW (W : Fin (D + 1) ⊕ K → A ⊕ G → Prop) (W' : Fin (D + 1) ⊕ K' → A' ⊕ G' → Prop) : Fin (D + 1) ⊕ (K ⊕ K') → (A ⊕ G) ⊕ (A' ⊕ G') → Prop
  | .inl m, .inl v => W (.inl m) v
  | .inl m, .inr v => W' (.inl m) v
  | .inr (.inl k), .inl v => W (.inr k) v
  | .inr (.inl _), .inr _ => False
  | .inr (.inr _), .inl _ => False
  | .inr (.inr k), .inr v => W' (.inr k) v

variable {W : Fin (D + 1) ⊕ K → A ⊕ G → Prop} {W' : Fin (D + 1) ⊕ K' → A' ⊕ G' → Prop}

theorem sW_l (f : Fin (D + 1) ⊕ K) (v) : sW W W' (Sum.map id Sum.inl f) (.inl v) ↔ W f v := by rcases f with m | k <;> exact Iff.rfl

theorem sW_r (f : Fin (D + 1) ⊕ K') (v) : sW W W' (Sum.map id Sum.inr f) (.inr v) ↔ W' f v := by rcases f with m | k <;> exact Iff.rfl

theorem sW_cardl (v) : Nat.card {f // sW W W' f (.inl v)} = Nat.card {f // W f v} :=
  (Nat.card_congr (Equiv.ofBijective (fun p : {f // W f v} => (⟨Sum.map id Sum.inl p.1, (sW_l _ _).2 p.2⟩ : {f // sW W W' f (.inl v)}))
    ⟨fun p q h => Subtype.ext (Sum.map_injective.2 ⟨Function.injective_id, Sum.inl_injective⟩ (congrArg Subtype.val h)), by
      rintro ⟨m | k | k, h⟩
      exacts [⟨⟨.inl m, h⟩, rfl⟩, ⟨⟨.inr k, h⟩, rfl⟩, h.elim]⟩)).symm

theorem sW_cardr (v) : Nat.card {f // sW W W' f (.inr v)} = Nat.card {f // W' f v} :=
  (Nat.card_congr (Equiv.ofBijective (fun p : {f // W' f v} => (⟨Sum.map id Sum.inr p.1, (sW_r _ _).2 p.2⟩ : {f // sW W W' f (.inr v)}))
    ⟨fun p q h => Subtype.ext (Sum.map_injective.2 ⟨Function.injective_id, Sum.inr_injective⟩ (congrArg Subtype.val h)), by
      rintro ⟨m | k | k, h⟩
      exacts [⟨⟨.inl m, h⟩, rfl⟩, h.elim, ⟨⟨.inr k, h⟩, rfl⟩]⟩)).symm

/-- the names of the vertices of the sum -/
abbrev cm (A A' G G' : Type) : (A ⊕ A') ⊕ (G ⊕ G') ≃ (A ⊕ G) ⊕ (A' ⊕ G') := Equiv.sumSumSumComm A A' G G'

theorem cm_l {u : (A ⊕ A') ⊕ (G ⊕ G')} {g : G} (h : cm A A' G G' u = .inl (.inr g)) : u = .inr (.inl g) := (cm A A' G G').injective h

theorem cm_r {u : (A ⊕ A') ⊕ (G ⊕ G')} {g : G'} (h : cm A A' G G' u = .inr (.inr g)) : u = .inr (.inr g) := (cm A A' G G').injective h

variable {xc : Basic E H → Option (A ⊕ G) → EV (D + 2)} {lc : Basic E H → Fin (D + 1) ⊕ K → EV (D + 2)} {xc' : Basic E H → Option (A' ⊕ G') → EV (D + 2)} {lc' : Basic E H → Fin (D + 1) ⊕ K' → EV (D + 2)}

theorem sum_cf (hD : 1 ≤ D) (C : CF 1 xc lc W) (C' : CF (-1) xc' lc' W') (h1 : ∀ y k v, 0 < lc y (.inr k) ⬝ᵥ xc' y (some v)) (h2 : ∀ y k v, 0 < lc' y (.inr k) ⬝ᵥ xc y (some v)) :
    TopFam E H (fun y u => xs (xc y) (xc' y) (cm A A' G G' u)) (fun y => ls (lc y) (lc' y)) (fun f u => sW W W' f (cm A A' G G' u)) ∧ P4 (fun f u => sW W W' f (cm A A' G G' u)) := by
  have lsl : ∀ y f, ls (lc y) (lc' y) (Sum.map id Sum.inl f) = lc y f := fun y f => by rcases f with m | k; exacts [((C.cor y).lh m).symm, rfl]
  have lsr : ∀ y f, ls (lc y) (lc' y) (Sum.map id Sum.inr f) = lc' y f := fun y f => by rcases f with m | k; exacts [((C'.cor y).lh m).symm, rfl]
  have tab : ∀ y f v, ls (lc y) (lc' y) f ⬝ᵥ xs (xc y) (xc' y) v = 0 ↔ sW W W' f v := by
    rintro y (m | k | k) (v | v)
    · show eh D m ⬝ᵥ _ = 0 ↔ _; rw [← (C.cor y).lh]; exact C.tab y _ v
    · show eh D m ⬝ᵥ _ = 0 ↔ _; rw [← (C'.cor y).lh]; exact C'.tab y _ v
    · exact C.tab y _ v
    · exact iff_of_false (h1 y k v).ne' id
    · exact iff_of_false (h2 y k v).ne' id
    · exact C'.tab y _ v
  have ehr : ∀ (m : Fin (D + 1)) a, Reg E H fun _ => eh D m a := fun m a => by simp only [eh, Pi.single_apply]; split_ifs; exacts [Reg.one, Reg.zero]
  -- the edges that stay
  have eL : ∀ g g', Eg W g g' → Edg (fun f u => sW W W' f (cm A A' G G' u)) (.inl g) (.inl g') := fun g g' ⟨a, b, k, k1, k2⟩ => ⟨fun q => a (Sum.inl.inj q), fun u hu => by
    rcases hv : cm A A' G G' u with v | v
    · rcases b v fun f f1 f2 => by have := hu (Sum.map id Sum.inl f) ((sW_l _ _).2 f1) ((sW_l _ _).2 f2); change sW W W' _ (cm A A' G G' u) at this; rw [hv] at this; exact (sW_l _ _).1 this with q | q
      · exact .inl (cm_l (by rw [hv, q]))
      · exact .inr (cm_l (by rw [hv, q]))
    · have := hu (.inr (.inl k)) k1 k2; change sW W W' _ (cm A A' G G' u) at this; rw [hv] at this; exact this.elim⟩
  have eR : ∀ g g', Eg W' g g' → Edg (fun f u => sW W W' f (cm A A' G G' u)) (.inr g) (.inr g') := fun g g' ⟨a, b, k, k1, k2⟩ => ⟨fun q => a (Sum.inr.inj q), fun u hu => by
    rcases hv : cm A A' G G' u with v | v
    · have := hu (.inr (.inr k)) k1 k2; change sW W W' _ (cm A A' G G' u) at this; rw [hv] at this; exact this.elim
    · rcases b v fun f f1 f2 => by have := hu (Sum.map id Sum.inr f) ((sW_r _ _).2 f1) ((sW_r _ _).2 f2); change sW W W' _ (cm A A' G G' u) at this; rw [hv] at this; exact (sW_r _ _).1 this with q | q
      · exact .inl (cm_r (by rw [hv, q]))
      · exact .inr (cm_r (by rw [hv, q]))⟩
  -- the bridge
  obtain ⟨g1, b1, b2⟩ := C.bri
  obtain ⟨g2, b3, b4⟩ := C'.bri
  have eB : Edg (fun f u => sW W W' f (cm A A' G G' u)) (.inl g1) (.inr g2) := ⟨Sum.inl_ne_inr, fun u hu => by
    have k : ∀ m : Fin (D + 1), m ≠ 0 → sW W W' (.inl m) (cm A A' G G' u) := fun m hm => hu (.inl m) ((b1 m).2 hm) ((b3 m).2 hm)
    rcases hv : cm A A' G G' u with v | v
    · rw [hv] at k; exact .inl (cm_l (by rw [hv, b2 v k]))
    · rw [hv] at k; exact .inr (cm_r (by rw [hv, b4 v k]))⟩
  have cL : ∀ g g' : G, Relation.ReflTransGen (Edg (fun f u => sW W W' f (cm A A' G G' u))) (.inl g) (.inl g') := fun g g' => Relation.ReflTransGen.lift Sum.inl eL _ _ (C.con g g')
  have cR : ∀ g g' : G', Relation.ReflTransGen (Edg (fun f u => sW W W' f (cm A A' G G' u))) (.inr g) (.inr g') := fun g g' => Relation.ReflTransGen.lift Sum.inr eR _ _ (C'.con g g')
  refine ⟨⟨fun y => pol_rn (pol_sum hD (C.cor y) (C'.cor y) (h1 y) (h2 y)) (cm A A' G G') (Equiv.refl _), fun y f u => tab y f _, fun u a => ?_, ?_, ?_, ⟨?_, ⟨_, _, eB⟩⟩, ?_⟩, ?_⟩
  · rcases cm A A' G G' u with v | v
    exacts [C.xr (some v) a, C'.xr (some v) a]
  · rintro (m | k | k) a
    exacts [ehr m a, C.lr _ a, C'.lr _ a]
  · rintro (g | g)
    exacts [(sW_cardl _).trans (C.P1 g), (sW_cardr _).trans (C'.P1 g)]
  · rintro (g | g) (g' | g')
    · exact cL g g'
    · exact ((cL g g1).tail eB).trans (cR g2 g')
    · exact ((cR g g2).tail (edg_symm' eB)).trans (cL g1 g')
    · exact cR g g'
  · rintro y (a | a) z h
    · exact C.P3 y a z fun f f1 ⟨g, f2⟩ => by rw [← lsl]; exact h _ ((sW_l _ _).2 f1) ⟨.inl g, (sW_l _ _).2 f2⟩
    · exact C'.P3 y a z fun f f1 ⟨g, f2⟩ => by rw [← lsr]; exact h _ ((sW_r _ _).2 f1) ⟨.inr g, (sW_r _ _).2 f2⟩
  · rintro (m | k | k) (g | g) h
    · obtain ⟨g', hg⟩ := C'.P4h m; exact ⟨.inr g', Sum.inr_ne_inl, hg⟩
    · obtain ⟨g', hg⟩ := C.P4h m; exact ⟨.inl g', Sum.inl_ne_inr, hg⟩
    · obtain ⟨g', q, hg⟩ := C.P4k k g h; exact ⟨.inl g', fun e => q (Sum.inl.inj e), hg⟩
    · exact h.elim
    · exact h.elim
    · obtain ⟨g', q, hg⟩ := C'.P4k k g h; exact ⟨.inr g', fun e => q (Sum.inr.inj e), hg⟩

variable {Φ Φ' : Type} [Fintype Φ] [Fintype Φ']

/-- THE SUM OF TWO OPEN FAMILIES -/
theorem sum_top (hD : 1 ≤ D) (hne : (Basic E H).Nonempty) {x : Basic E H → A ⊕ G → EV (D + 2)} {l : Basic E H → Φ → EV (D + 2)} {Z : Φ → A ⊕ G → Prop} {x' : Basic E H → A' ⊕ G' → EV (D + 2)} {l' : Basic E H → Φ' → EV (D + 2)} {Z' : Φ' → A' ⊕ G' → Prop}
    (T : TopFam E H x l Z) (Q : P4 Z) (T' : TopFam E H x' l' Z') (Q' : P4 Z') :
    ∃ (G2 Φ2 : Type) (_ : Fintype G2) (_ : Fintype Φ2) (x2 : Basic E H → (A ⊕ A') ⊕ G2 → EV (D + 2)) (l2 : Basic E H → Φ2 → EV (D + 2)) (Z2 : Φ2 → (A ⊕ A') ⊕ G2 → Prop), TopFam E H x2 l2 Z2 ∧ P4 Z2 ∧
      (∀ (O : Type) (F : Basic E H → O → Fin D → ℝ) (e : O → A), Mark x Z F e → Mark x2 Z2 F (Sum.inl ∘ e)) ∧ ∀ (O : Type) (F : Basic E H → O → Fin D → ℝ) (e : O → A'), Mark x' Z' F e → Mark x2 Z2 F (Sum.inr ∘ e) := by
  obtain ⟨G0, K, _, _, xc, lc, W, C, mC⟩ := cf_of hne T Q (t := 1) (by norm_num)
  obtain ⟨G0', K', _, _, xc', lc', W', C', mC'⟩ := cf_of hne T' Q' (t := -1) (by norm_num)
  have C : CF 1 xc lc W := by simpa using C
  have C' : CF (-1) xc' lc' W' := by simpa using C'
  have ezr : ∀ a, Reg E H fun _ => ez D a := fun a => by simp only [ez, Pi.single_apply]; split_ifs; exacts [Reg.one, Reg.zero]
  have hSr : ∀ a, Reg E H fun _ => hS D a := fun a => by
    simp only [hS, Finset.sum_apply]; exact Reg.sum _ fun j => by simp only [eh, Pi.single_apply]; split_ifs; exacts [Reg.one, Reg.zero]
  have p1 : ∀ y k, 0 < lc y (.inr k) ⬝ᵥ ez D := fun y k => by have := (C.cor y).k0 k; rwa [(C.cor y).v0, one_smul] at this
  have p2 : ∀ y k, 0 < -(lc' y (.inr k) ⬝ᵥ ez D) := fun y k => by have := (C'.cor y).k0 k; rwa [(C'.cor y).v0, neg_smul, one_smul, dotProduct_neg] at this
  obtain ⟨n, nr, hn⟩ := big (E := E) (H := H) (ι := (K × (A' ⊕ G0')) ⊕ (K' × (A ⊕ G0)))
    (a := Sum.elim (fun p y => lc y (.inr p.1) ⬝ᵥ xc' y (some p.2)) fun p y => lc' y (.inr p.1) ⬝ᵥ xc y (some p.2))
    (b := Sum.elim (fun p y => (hS D ⬝ᵥ xc' y (some p.2)) * (lc y (.inr p.1) ⬝ᵥ ez D)) fun p y => (-(lc' y (.inr p.1) ⬝ᵥ ez D)) * (hS D ⬝ᵥ xc y (some p.2)))
    (by rintro (p | p); exacts [Reg.dot (C.lr _) (C'.xr _), Reg.dot (C'.lr _) (C.xr _)])
    (by rintro (p | p); exacts [(Reg.dot hSr (C'.xr _)).mul (Reg.dot (C.lr _) ezr), (Reg.neg (Reg.dot (C'.lr _) ezr)).mul (Reg.dot hSr (C.xr _))])
    (by rintro (p | p) y; exacts [mul_pos ((C'.cor y).sumpos _) (p1 y _), mul_pos (p2 y _) ((C.cor y).sumpos _)])
  have S := C'.shear nr
  obtain ⟨R1, R2⟩ := sum_cf hD C S (fun y k v => by
      have := hn (.inl (k, v)) y
      simp only [Sum.elim_inl] at this
      rw [shE_app, dotProduct_add, dotProduct_smul, smul_eq_mul]; linarith) fun y k v => by
      have := hn (.inr (k, v)) y
      simp only [Sum.elim_inr] at this
      rw [shF, sub_dotProduct, smul_dotProduct, smul_eq_mul]; linarith
  refine ⟨G0 ⊕ G0', Fin (D + 1) ⊕ (K ⊕ K'), inferInstance, inferInstance, _, _, _, R1, R2, fun O F e m => ?_, fun O F e m => ?_⟩
  · have m := mC O F e m
    obtain ⟨k, hk⟩ := m.fac
    refine ⟨Sum.inl_injective.comp m.inj, ⟨.inr (.inl k), fun u => ?_⟩, m.shp⟩
    show sW W W' _ _ ↔ _
    rcases hv : cm A A' G0 G0' u with v | v
    · refine (hk v).trans (exists_congr fun o => ⟨fun h => (cm A A' G0 G0').injective (by rw [hv, h]; rfl), fun h => ?_⟩)
      rw [h] at hv; exact (Sum.inl.inj hv).symm
    · exact iff_of_false id (by rintro ⟨o, h⟩; rw [h] at hv; exact Sum.inl_ne_inr hv)
  · have m := (mC' O F e m).shear n
    obtain ⟨k, hk⟩ := m.fac
    refine ⟨Sum.inr_injective.comp m.inj, ⟨.inr (.inr k), fun u => ?_⟩, m.shp⟩
    show sW W W' _ _ ↔ _
    rcases hv : cm A A' G0 G0' u with v | v
    · exact iff_of_false id (by rintro ⟨o, h⟩; rw [h] at hv; exact Sum.inr_ne_inl hv)
    · refine (hk v).trans (exists_congr fun o => ⟨fun h => (cm A A' G0 G0').injective (by rw [hv, h]; rfl), fun h => ?_⟩)
      rw [h] at hv; exact (Sum.inr.inj hv).symm

end

end PT4.Dma
