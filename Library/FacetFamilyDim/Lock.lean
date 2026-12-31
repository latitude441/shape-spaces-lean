/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetFamilyDim.Known
public import Library.FacetEveryDimension.Host
public import Library.FacetFamilyDim.Onewin
public import Library.FacetEveryDimension.Pol

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
THE LOCK OF THE FAMILY, seen from the forms with a zero off the facet vectors (`fam_lock`), for any set S of members.

Notes on the statements. For every r. No cited theorem.

=== STATEMENTS
* fam_lock : Here d = r + 4 and the vectors are in R^(r+5), for any r >= 0. The lock of a family with any index set, seen from the forms with a zero off the facet vectors (`fam_lock`).
-/

/-! # Facet family dim: lock

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix

namespace PT4.Fdm.W

open PT4.Dm PT4.Dm.W

open PT4.Dim (F5 FF Ix Base Vtx TL TL_base TL_pp TL_qq)

open PT4.Dim.K (GoodK RigFor Mx bv plane cell_vtx ok_valid)

open PT4.Cls (Inc1 PG Grid Same)

open PT4.Arith (pt side Ell)

section

variable {r nb : ℕ} {J C : Type} {d : Pd r J} {A : Dat r J nb} {W Δ B : ℕ} {q : J → C}

/-- THE LOCK OF THE FAMILY, seen from the forms with a zero off the facet vectors -/
theorem fam_lock {S α κ : Type} {n m a0 c0 : ℕ} {f : S → ℕ → ℝ} {gg : ℕ → ℝ} {E : S → κ → Ell} {ok : ZMod n → ZMod m → Prop} {x : S → α → ℝ} {Q : ℕ} (M : MovFam n m f gg E ok x Q) {g : S → C → FF r}
    (H : ∀ s, Mb d A W Δ B q (g s) n m a0 c0 (f s) gg (E s) ok) (L : OneLat fun s => XX d A q (g s) n m (f s) gg (E s) ok)
    {E' : Type} [AddCommGroup E'] [Module ℝ E'] [FiniteDimensional ℝ E'] (dE : finrank ℝ E' = 5 + r) (s : S) (y : Ix n m κ r (Kp r J ⊕ C) → E')
    (hy : ∀ T : Dual ℝ (FF r), (∀ i, 0 ≤ T (XX d A q (g s) n m (f s) gg (E s) ok i)) → (∃ i, ¬ IsC i ∧ T (XX d A q (g s) n m (f s) gg (E s) ok i) = 0) →
      ∃ φ : Dual ℝ E', ∀ i, 0 ≤ φ (y i) ∧ (φ (y i) = 0 ↔ T (XX d A q (g s) n m (f s) gg (E s) ok i) = 0)) :
    ∃ (s' : S) (Φ : FF r ≃ₗ[ℝ] E'), ∀ i, ∃ l : ℝ, 0 < l ∧ Φ (XX d A q (g s') n m (f s') gg (E s') ok i) = l • y i := by
  classical
  let B' : S → Base n m κ := fun s => gbase n m (f s) gg (E s) ok
  let Ls : S → Kp r J ⊕ C → FF r := fun s => wL d A (dg d q (g s)) (g s)
  -- one form for each zero set
  have hE : ∀ Z : Set (Ix n m κ r (Kp r J ⊕ C)), ∃ φ : Dual ℝ E', (∃ (s' : S) (T : Dual ℝ (FF r)), (∀ i, 0 ≤ T ((B' s').vec (Ls s') i)) ∧ (∃ i, ¬ IsC i ∧ T ((B' s').vec (Ls s') i) = 0) ∧ Z = {i | T ((B' s').vec (Ls s') i) = 0}) →
      ∀ i, 0 ≤ φ (y i) ∧ (φ (y i) = 0 ↔ i ∈ Z) := fun Z => by
    by_cases k : ∃ (s' : S) (T : Dual ℝ (FF r)), (∀ i, 0 ≤ T ((B' s').vec (Ls s') i)) ∧ (∃ i, ¬ IsC i ∧ T ((B' s').vec (Ls s') i) = 0) ∧ Z = {i | T ((B' s').vec (Ls s') i) = 0}
    · obtain ⟨s', T, h1, ⟨i, h2, h3⟩, rfl⟩ := k
      obtain ⟨T', t1, t2⟩ := L s' s T h1
      obtain ⟨φ, hφ⟩ := hy T' t1 ⟨i, h2, (t2 i).2 h3⟩
      exact ⟨φ, fun _ i => ⟨(hφ i).1, (hφ i).2.trans (t2 i)⟩⟩
    · exact ⟨0, fun h => absurd h k⟩
  choose F hF using hE
  have sys : ∀ (s' : S) (T : Dual ℝ (FF r)), (∀ i, 0 ≤ T ((B' s').vec (Ls s') i)) → (∃ i, ¬ IsC i ∧ T ((B' s').vec (Ls s') i) = 0) →
      ∀ i, 0 ≤ F {i | T ((B' s').vec (Ls s') i) = 0} (y i) ∧ (F {i | T ((B' s').vec (Ls s') i) = 0} (y i) = 0 ↔ T ((B' s').vec (Ls s') i) = 0) := fun s' T h1 h2 => hF _ ⟨s', T, h1, h2, rfl⟩
  have sysc : ∀ s' t c T, (B' s').valid (Ls s') t c T → ∀ i, 0 ≤ F {i | TL ((B' s').A t c) T ((B' s').vec (Ls s') i) = 0} (y i) ∧
      (F {i | TL ((B' s').A t c) T ((B' s').vec (Ls s') i) = 0} (y i) = 0 ↔ TL ((B' s').A t c) T ((B' s').vec (Ls s') i) = 0) := fun s' t c T o =>
    sys s' _ o ⟨.v t, (fun ⟨c, h⟩ => by cases h), by rw [Base.vec, TL_base]; exact ((M.good s').av _ _ _).2.2 (.inl rfl)⟩
  have nz := (H s).nn.1; have mz := (H s).nn.2
  have sg : (B' s).GSys (Ls s) y fun t c T => F {i | TL ((B' s).A t c) T ((B' s).vec (Ls s) i) = 0} := ⟨dE, fun t c T o => sysc s t c T o⟩
  obtain ⟨d5, mv, mu, mc⟩ := plane (M.good s) (H s).c1 sg
  obtain ⟨s', Ψ, hΨ⟩ := M.rig s (Mx y) d5 (Sum.elim (fun i => ⟨_, mv i⟩) (Sum.elim (fun i => ⟨_, mu i⟩) fun i => ⟨_, mc i⟩))
    (fun t c => (F {i | TL ((B' s).A t c) ∅ ((B' s).vec (Ls s) i) = 0}).comp (Mx y).subtype) (by
      intro t c o
      have w := sysc s t c ∅ (ok_valid (M.good s) (H s).c1 o ∅)
      rintro (i | i | i)
      · have := w (.v i); rw [Base.vec, TL_base] at this; exact this
      · have := w (.u i); rw [Base.vec, TL_base] at this; exact this
      · have := w (.cap i); rw [Base.vec, TL_base] at this; exact this)
  have zeq : ∀ t c, ok t c → {i | TL ((B' s).A t c) ∅ ((B' s).vec (Ls s) i) = 0} = {i | TL ((B' s').A t c) ∅ ((B' s').vec (Ls s') i) = 0} := by
    intro t c o
    ext i
    show TL _ _ _ = 0 ↔ TL _ _ _ = 0
    rcases i with i | i | i | i | i | i <;> simp only [Base.vec]
    · rw [TL_base, TL_base]; exact ((M.good s).av t c i).2.trans ((M.good s').av t c i).2.symm
    · rw [TL_base, TL_base]; exact ((M.good s).au t c i).2.trans ((M.good s').au t c i).2.symm
    · rw [TL_base, TL_base]
      have := (M.same s s' i t.val c.val (ZMod.val_lt t) (ZMod.val_lt c)).2
      rw [← PT4.Arith.T_vec, ← PT4.Arith.T_vec] at this
      exact this
    · rw [TL_pp, TL_pp]
    · rw [TL_qq ((M.good s).one _ _), TL_qq ((M.good s').one _ _)]
    · exact iff_of_false ((H s).c1 t c o ∅ i).ne' ((H s').c1 t c o ∅ i).ne'
  refine ⟨s', ?_⟩
  let ZZ : Set (Set (Ix n m κ r (Kp r J ⊕ C))) := {Z | ∀ i ∈ Z, ∃ c, i = .l (.inr c)}
  exact lockSet n m r κ _ (B' s') (Ls s') ZZ (M.good s') (H s').c1 (H s').c2 (fun Z hZ i hi => by obtain ⟨c, hc⟩ := hZ i hi; exact ⟨_, hc⟩) ((H s').kn fun Z hZ => hZ) E' dE y
    (fun T => F {i | T ((B' s').vec (Ls s') i) = 0}) (fun T hT hZ => sys s' T hT.1 (by
      by_contra k
      push Not at k
      exact hZ fun i hi => by by_contra c; exact k i c hi))
    ⟨Ψ, fun t c o => by
      obtain ⟨l, l0, hl⟩ := hΨ t c o
      refine ⟨l, l0, fun e' => ?_⟩
      show F {i | TL ((B' s').A t c) ∅ ((B' s').vec (Ls s') i) = 0} _ = _
      rw [← zeq t c o]; exact hl e'⟩

end

end PT4.Fdm.W
