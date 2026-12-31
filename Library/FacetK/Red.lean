/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Joint.Exist
public import Library.Face.Pu
public import Library.Classes.Uniqueness
public import Library.Classes.Model
public import Library.Classes.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The reduction step for a system in the weak sense, with signs and zeros only. If vectors G_v and forms F(t,r) (for the valid cells) have the signs and zeros of the system, the forms are, up to one linear isomorphism and positive factors, the cell forms of planar columns with the property R. Also the facts of a weak system on the common vertex set `VV` (`form_c`, `known_c`, `out_c`, `spans_c`, `ker_c`, `row_c`, `rig_c`).
That: only the signs and zeros of the forms are used there.

Notes on the statements. R is any property. No cited theorem, no table.

=== STATEMENTS
* first0 : Let vectors G_v and linear forms F(t,r), for the valid cells (t,r) of a system, have the signs and zeros of the system. Let R be any property of planar columns that follows from the polygon condition, the integer columns and the cap conditions. Then there are planar columns a with the property R and one linear isomorphism that carries each F(t,r) to a positive multiple of T(a_t, (r,r^2)). The G_v need not be the vertices of a polytope with the face lattice of the system.
* rig_c, form_c, known_c, out_c, spans_c, ker_c, row_c : This fact and the basic facts of a system, written for the set of names that depends only on the number c of the further columns.
-/

/-! # Facet k: red

An extract: this file holds only a part of the declarations of a larger file. -/

open PT4.Red hiding val aff

open Module PT4.Arith

open PT4.Cls (VV EE gv okc Incc Same EE_cap gv_vec okc_same incc_same)

namespace PT4.Face.J

section

variable {ι : Type} {N1 M1 c : ℕ} {X : Finset ℝ} {C : ι → Ell}

/-- the reduction step, with signs and zeros only -/
theorem first0 (L : Layout N1 M1 X C) (hC : ∀ k : ℕ, ∀ x ∈ X, x ≠ k) (R : (ZMod (nn N1 X) → ℝ × ℝ) → Prop)
    (rg : ∀ a : ZMod (nn N1 X) → ℝ × ℝ, Poly a → (∀ t, ∀ k : ℕ, col N1 X t.val = k → a t = pt (k : ℝ)) →
      (∀ i : ι, ∃ f g : Fin 3 → ℝ, ∀ t r, ok N1 M1 X C t r → 0 ≤ PT4.Arith.aff f (a t) + PT4.Arith.aff g (pt (r.val : ℝ)) ∧
        (PT4.Arith.aff f (a t) + PT4.Arith.aff g (pt (r.val : ℝ)) = 0 ↔ (C i).F (col N1 X t.val) (r.val : ℝ) = 0)) → R a)
    (G : Vtx ι N1 M1 X → ℝ × (Fin 4 → ℝ)) (F : ZMod (nn N1 X) → ZMod (mm M1) → Dual ℝ (ℝ × (Fin 4 → ℝ)))
    (hF' : ∀ t r, ok N1 M1 X C t r → ∀ i, 0 ≤ F t r (G i) ∧ (F t r (G i) = 0 ↔ Inc N1 M1 X C t r i)) :
    ∃ (a₀ : ZMod (nn N1 X) → ℝ × ℝ) (Ψ : (ℝ × (Fin 4 → ℝ)) ≃ₗ[ℝ] (Fin 5 → ℝ)), R a₀ ∧
      ∀ t r, ok N1 M1 X C t r → ∃ k : ℝ, 0 < k ∧ ∀ x, F t r x = k * T (a₀ t) (pt (r.val : ℝ)) (Ψ x) := by
  have hn3 : 3 ≤ nn N1 X := by simp only [nn]; omega
  have hn : 4 ≤ nn N1 X := by simp only [nn]; omega
  have hm : 4 ≤ mm M1 := by simp only [mm]; omega
  have hS : Side (fun t => G (Sum.inl t)) (fun r => G (Sum.inr (Sum.inl r)))
      (fun c => G (Sum.inr (Sum.inr c))) F (ok N1 M1 X C) (rim N1 M1 X C) :=
    { fv := fun t r o i => hF' t r o (Sum.inl i)
      fu := fun t r o j => hF' t r o (Sum.inr (Sum.inl j))
      fw := fun t r o c => hF' t r o (Sum.inr (Sum.inr c))
      off := L.off
      row := L.row
      dom := L.dom }
  have hS' : Side (fun r => G (Sum.inr (Sum.inl r))) (fun t => G (Sum.inl t))
      (fun c => G (Sum.inr (Sum.inr c))) (fun r t => F t r) (fun r t => ok N1 M1 X C t r)
      (fun c r t => rim N1 M1 X C c t r) :=
    { fv := fun r t o j => hF' t r o (Sum.inr (Sum.inl j))
      fu := fun r t o i => hF' t r o (Sum.inl i)
      fw := fun r t o c => hF' t r o (Sum.inr (Sum.inr c))
      off := fun c => by obtain ⟨t, r, o, nr⟩ := L.off c; exact ⟨r, t, o, nr⟩
      row := L.colu
      dom := L.dom' }
  have hd : finrank ℝ (ℝ × (Fin 4 → ℝ)) = 5 := by simp
  have sub : ∀ x ∈ Cols N1 X, x ∈ Cols (N1 + 100) X := by
    rintro x (hx | ⟨k, hk, rfl⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨k, by omega, rfl⟩
  have tI : ∀ t : ZMod (nn N1 X), ∀ x, col N1 X t.val = x → x ∈ Cols (N1 + 100) X → ((puCidx N1 X x : ℕ) : ZMod (nn N1 X)) = t := by
    intro t x e hx
    obtain ⟨lt, e2⟩ := puCidxSpec L hx
    have := puColInj L lt (ZMod.val_lt t) (e2.trans e.symm)
    rw [this, ZMod.natCast_zmod_val]
  -- the completion step
  obtain ⟨a₀, hR, Ψ, hΨ⟩ := PT4.Cls.completion_set (N := (N1 : ℤ) + 100) (M := (M1 : ℤ) + 100) hn hm hd hS hS' L.conn (by omega) (by omega)
    (puIota N1 X) (puIota' M1)
    (fun k l k0 k1 l0 l1 e => by
      have hk := puIotaCol L k0 k1
      have hl := puIotaCol L l0 l1
      rw [e] at hk
      exact_mod_cast hk.symm.trans hl)
    (fun k l k0 k1 l0 l1 e => by
      have hk := puIota'Val (M1 := M1) k0 k1
      have hl := puIota'Val (M1 := M1) l0 l1
      rw [e] at hk
      exact_mod_cast hk.symm.trans hl)
    (fun i h1 h2 => by
      obtain ⟨j, j1, j2, hr⟩ := L.capD i h1 h2
      exact ⟨j, j1, j2, puLayOf L (fun a b hab => by simp only [Int.rimD, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) hr⟩)
    (fun i h1 h2 => by
      obtain ⟨j, j1, j2, hr⟩ := L.capX i h1 h2
      exact ⟨j, j1, j2, puLayOf L (fun a b hab => by simp only [Int.rimX, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) hr⟩)
    (fun j h1 h2 => by
      obtain ⟨i, i1, i2, hr⟩ := L.capD' j h1 h2
      exact ⟨i, i1, i2, puLayOf L (fun a b hab => by simp only [Int.rimD', List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) hr⟩)
    (fun j h1 h2 => by
      obtain ⟨i, i1, i2, hr⟩ := L.capX' j h1 h2
      exact ⟨i, i1, i2, puLayOf L (fun a b hab => by simp only [Int.rimX', List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) hr⟩)
    (c := (N1 : ℤ) + 40) (d := (N1 : ℤ) + 48) (c' := (M1 : ℤ) + 45) (c1 := (N1 : ℤ) + 47) (c1' := (M1 : ℤ) + 56)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (puLayOf L (fun a b hab => by simp only [Int.rimL1, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) L.capL1)
    (puLayOf L (fun a b hab => by simp only [Int.rimL2, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) L.capL2)
    (puLayOf L (fun a b hab => by simp only [Int.rimL3, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) L.capL3)
    R (fun r => pt (r.val : ℝ))
    (fun a b wv pa pb cc ha hb => by
      have bE : ∀ r : ZMod (mm M1), b r = pt (r.val : ℝ) := by
        intro r
        have r1 : (r.val : ℤ) ≤ (M1 : ℤ) + 100 := by have := ZMod.val_lt r; simp only [mm] at this; omega
        have e := hb (r.val : ℤ) (by positivity) r1
        have er : puIota' M1 (r.val : ℤ) = r := by
          show (((r.val : ℤ).toNat : ℕ) : ZMod (mm M1)) = r
          rw [Int.toNat_natCast]
          exact ZMod.natCast_zmod_val r
        rw [er] at e
        rw [e]; simp [pt]
      refine ⟨rg a pa (fun t k e => ?_) (fun i => ?_), bE⟩
      · have hk : k ≤ N1 + 100 := by
          rcases L.mem t.val (ZMod.val_lt t) with hX | ⟨k', hk', e'⟩
          · exact absurd e (hC k _ hX)
          · rw [e] at e'; have : k = k' := by exact_mod_cast e'
            omega
        have e1 := ha (k : ℤ) (by positivity) (by omega)
        simp only [puIota, Int.cast_natCast] at e1
        rw [← tI t k e (Or.inr ⟨k, hk, rfl⟩), e1]; simp [pt]
      · refine ⟨![wv (Sum.inl i) 0, wv (Sum.inl i) 1, wv (Sum.inl i) 2], ![0, wv (Sum.inl i) 3, wv (Sum.inl i) 4], fun t r o => ?_⟩
        have T0 := cc (Sum.inl i) t r o
        rw [bE] at T0
        have e2 : PT4.Arith.aff ![wv (Sum.inl i) 0, wv (Sum.inl i) 1, wv (Sum.inl i) 2] (a t) + PT4.Arith.aff ![0, wv (Sum.inl i) 3, wv (Sum.inl i) 4] (pt (r.val : ℝ)) = T (a t) (pt (r.val : ℝ)) (wv (Sum.inl i)) := by
          simp only [T, PT4.Arith.aff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
        rw [e2]; exact ⟨T0.1, T0.2.trans ⟨fun q => q.1, fun q => ⟨q, o⟩⟩⟩)
  exact ⟨a₀, Ψ, hR, hΨ⟩

theorem incc_inc (t : ZMod (nn N1 X)) (r : ZMod (mm M1)) (i : Vtx ι N1 M1 X) (hv : ok N1 M1 X C t r) : Incc N1 M1 X.card X C t r i ↔ Inc N1 M1 X C t r i := by
  rcases i with i | j | κ
  · exact Iff.rfl
  · exact Iff.rfl
  · show (EE N1 M1 X.card X C κ).F _ _ = 0 ↔ (_ ∧ _)
    rw [EE_cap]; exact ⟨fun e => ⟨e, hv⟩, fun e => e.1⟩

theorem form_c (hA : SysJ N1 M1 X C) (h : X.card = c) {t : ZMod (N1 + c + 100 + 1)} {r : ZMod (mm M1)} (o : okc N1 M1 c X C t r) (v : VV ι N1 M1 c) :
    0 ≤ T (pt (col N1 X t.val)) (pt (r.val : ℝ)) (gv N1 M1 c X C v) ∧ (T (pt (col N1 X t.val)) (pt (r.val : ℝ)) (gv N1 M1 c X C v) = 0 ↔ Incc N1 M1 c X C t r v) := by
  subst h
  have o' := (PT4.Cls.okc_iff (N1 := N1) (X := X) t r).1 o
  rw [incc_inc (N1 := N1) (X := X) t r v o', gv_vec]
  exact form_val hA o' v

theorem known_c (hA : SysJ N1 M1 X C) (h : X.card = c) (v v' : VV ι N1 M1 c) (H : ∀ t r, okc N1 M1 c X C t r → Incc N1 M1 c X C t r v → Incc N1 M1 c X C t r v') : v = v' := by
  subst h
  exact known hA v v' fun t r o i => (incc_inc (N1 := N1) (X := X) t r v' o).1 (H t r ((PT4.Cls.okc_iff (N1 := N1) (X := X) t r).2 o) ((incc_inc (N1 := N1) (X := X) t r v o).2 i))

theorem out_c (hA : SysJ N1 M1 X C) (h : X.card = c) (v : VV ι N1 M1 c) : ∃ t r, okc N1 M1 c X C t r ∧ ¬ Incc N1 M1 c X C t r v := by
  subst h
  obtain ⟨t, r, o, i⟩ := out hA v
  exact ⟨t, r, (PT4.Cls.okc_iff (N1 := N1) (X := X) t r).2 o, fun k => i ((incc_inc (N1 := N1) (X := X) t r v o).1 k)⟩

theorem spans_c (hA : SysJ N1 M1 X C) (h : X.card = c) : Submodule.span ℝ (Set.range (gv N1 M1 c X C)) = ⊤ := by
  subst h
  rw [show gv N1 M1 X.card X C = vec N1 M1 X C from funext gv_vec]; exact spans hA

theorem ker_c [Finite ι] (hA : SysJ N1 M1 X C) (h : X.card = c) (v : VV ι N1 M1 c) (e : Fin 5 → ℝ)
    (H : ∀ t r, okc N1 M1 c X C t r → Incc N1 M1 c X C t r v → T (pt (col N1 X t.val)) (pt (r.val : ℝ)) e = 0) : ∃ l : ℝ, e = l • gv N1 M1 c X C v := by
  subst h
  have L := layout hA
  have H' : ∀ t r, ok N1 M1 X C t r → Inc N1 M1 X C t r v → TT N1 M1 X t r e = 0 := fun t r o i => H t r ((PT4.Cls.okc_iff (N1 := N1) (X := X) t r).2 o) ((incc_inc (N1 := N1) (X := X) t r v o).2 i)
  rw [gv_vec]
  rcases v with s | j | κ
  · exact puKerV L s e H'
  · exact puKerU L j e H'
  · obtain ⟨l, hl⟩ := L.ker κ e fun t r hr => H' t r hr.2 hr
    exact ⟨l, hl⟩

theorem row_c (hA : SysJ N1 M1 X C) (h : X.card = c) (r : ZMod (mm M1)) : ∃ t, okc N1 M1 c X C t r := by
  subst h
  obtain ⟨t, o, -, -⟩ := row_free hA r 0 0
  exact ⟨t, (PT4.Cls.okc_iff (N1 := N1) (X := X) t r).2 o⟩

theorem rig_c [Finite ι] (hA : SysJ N1 M1 X C) (h : X.card = c) (R : (ZMod (N1 + c + 100 + 1) → ℝ × ℝ) → Prop)
    (rg : ∀ a : ZMod (N1 + c + 100 + 1) → ℝ × ℝ, Poly a → (∀ t, ∀ k : ℕ, col N1 X t.val = k → a t = pt (k : ℝ)) →
      (∀ i : ι, ∃ f g : Fin 3 → ℝ, ∀ t r, okc N1 M1 c X C t r → 0 ≤ PT4.Arith.aff f (a t) + PT4.Arith.aff g (pt (r.val : ℝ)) ∧
        (PT4.Arith.aff f (a t) + PT4.Arith.aff g (pt (r.val : ℝ)) = 0 ↔ (C i).F (col N1 X t.val) (r.val : ℝ) = 0)) → R a)
    (G : VV ι N1 M1 c → ℝ × (Fin 4 → ℝ)) (F : ZMod (N1 + c + 100 + 1) → ZMod (mm M1) → Dual ℝ (ℝ × (Fin 4 → ℝ)))
    (hF' : ∀ t r, okc N1 M1 c X C t r → ∀ i, 0 ≤ F t r (G i) ∧ (F t r (G i) = 0 ↔ Incc N1 M1 c X C t r i)) :
    ∃ (a₀ : ZMod (N1 + c + 100 + 1) → ℝ × ℝ) (Ψ : (ℝ × (Fin 4 → ℝ)) ≃ₗ[ℝ] (Fin 5 → ℝ)), R a₀ ∧
      ∀ t r, okc N1 M1 c X C t r → ∃ k : ℝ, 0 < k ∧ ∀ x, F t r x = k * T (a₀ t) (pt (r.val : ℝ)) (Ψ x) := by
  subst h
  obtain ⟨a₀, Ψ, h1, h3⟩ := first0 (layout hA) (fun k x hx e => (hA.hX x hx).2.2 k (by exact_mod_cast e)) R
    (fun a pa ha hc => rg a pa ha (fun i => by obtain ⟨f, g, k⟩ := hc i; exact ⟨f, g, fun t r hh => k t r ((PT4.Cls.okc_iff (N1 := N1) (X := X) t r).1 hh)⟩)) G F
    (fun t r o i => by rw [← incc_inc (N1 := N1) (X := X) t r i o]; exact hF' t r ((PT4.Cls.okc_iff (N1 := N1) (X := X) t r).2 o) i)
  exact ⟨a₀, Ψ, h1, fun t r hh => h3 t r ((PT4.Cls.okc_iff (N1 := N1) (X := X) t r).1 hh)⟩

end

end PT4.Face.J
