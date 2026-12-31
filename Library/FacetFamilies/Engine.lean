/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetFamilies.System
public import Library.Universal.Eng

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

InputZ is PT4.Eng.Input with SysZ in place of PT4.Cls.Sys0; all other fields are equal. engineZ: InputZ gives one vertex set V with more than N1 names and polytopes Q y with one face lattice; Q y and Q y' are projectively equivalent with names exactly if y = y'; every realization of the lattice is projectively equivalent with names to exactly one Q y; the class of y has a realization over L exactly if L has all numbers of X y. engineQ names Q y. The last `example` shows that the engine follows, with its own statement as type.

The engine with the weaker condition.
facts: for one system, on the common vertex set: a chart, the polytope, the coordinates, and the two directions of the completion. One lattice: in a chart the faces are the zero sets of forms >= 0 on the vectors; the lattice lemma moves such forms from y to y'. A realization w gives a planar list a with the polygon and cap conditions (first); `rigid` makes a the columns of some y'; the cells and their vertices are the same for y and y', so w is equivalent to Q y' (finish). Separation and fields: the vectors of the vertices of the host do not depend on the further caps, so an equivalence of Q y with w gives one of the host with no further cap with w at these vertices (host_proj); the columns_eq, X_eq_of_col and down_c for the host with no further cap then give X y = X y', and the numbers of X y in L.

Notes on the statements. PU6.IsPolytope, PU6.IsCombIso, PU6.IsProjIso, Grid, Same, Poly, col, okc are the definitions. "Every realization" is each w with an isomorphism of the lattices, w itself not assumed to be near Q y.

=== STATEMENTS
* facts, host_proj : THE ENGINE WITH THE WEAKER CONDITION: the engine PT4.Eng.engine holds, with the same conclusion, if its input has the system `SysZ` in the place of PT4.Cls.Sys0: the 4-polytopes Q_y have one face lattice, Q_y and Q_y' are projectively equivalent with names only for y = y', every realization of this lattice is projectively equivalent with names to exactly one Q_y, and the class of Q_y has a member over a subfield L of R if and only if all columns of y are in L. The old input gives the new one, so the engine follows.
-/

/-! # Facet families: engine

An extract: this file holds only a part of the declarations of a larger file. -/

open Module PT4.Red PT4.Arith

namespace PT4.Fg

section

variable {V W κ : Type} {g : V → Fin 5 → ℝ} {P P' : V → Fin 4 → ℝ}

theorem Chart.comp (h : Chart g P) (e : W → V) : Chart (fun a => g (e a)) fun a => P (e a) := by
  obtain ⟨θ, ρ, k⟩ := h
  exact ⟨θ, fun a => ρ (e a), fun a => k (e a)⟩

theorem Chart.proj (h : Chart g P) (h' : Chart g P') : PU6.IsProjIso P P' (Equiv.refl V) := by
  obtain ⟨θ, ρ, k⟩ := h
  obtain ⟨θ', ρ', k'⟩ := h'
  refine ⟨θ.trans θ'.symm, fun v => (ρ v)⁻¹ * ρ' v, fun v => ⟨mul_pos (inv_pos.2 (k v).1) (k' v).1, ?_⟩⟩
  have e : θ (1, P v) = (ρ v)⁻¹ • g v := by rw [(k v).2, smul_smul, inv_mul_cancel₀ (k v).1.ne', one_smul]
  rw [LinearEquiv.trans_apply, e, (k' v).2, smul_smul, map_smul, θ'.symm_apply_apply]
  rfl

end

section

variable {ι : Type} {N1 M1 c : ℕ} {X X' : Finset ℝ} {C C' : ι → Ell}

/-- forms F for the valid cells: F is ≥ 0 at the points w, it is 0 at the vertices of the cell only, and in the chart Ψ it is the form of the points a t and (r, r^2) -/
def Forms (N1 M1 c : ℕ) (X : Finset ℝ) (C : ι → Ell) (w : PT4.Cls.VV ι N1 M1 c → Fin 4 → ℝ) (F : ZMod (N1 + c + 100 + 1) → ZMod (mm M1) → Dual ℝ (ℝ × (Fin 4 → ℝ)))
    (a : ZMod (N1 + c + 100 + 1) → ℝ × ℝ) (Ψ : (ℝ × (Fin 4 → ℝ)) ≃ₗ[ℝ] (Fin 5 → ℝ)) : Prop :=
  ∀ t r, PT4.Cls.okc N1 M1 c X C t r → (∀ v, 0 ≤ F t r ((1 : ℝ), w v) ∧ (F t r ((1 : ℝ), w v) = 0 ↔ PT4.Cls.Incc N1 M1 c X C t r v)) ∧
    ∃ k : ℝ, 0 < k ∧ ∀ x, F t r x = k * PT4.Red.T (a t) (pt (r.val : ℝ)) (Ψ x)

/-- the cap condition of a planar list a -/
def CapC (N1 M1 c : ℕ) (X : Finset ℝ) (C : ι → Ell) (a : ZMod (N1 + c + 100 + 1) → ℝ × ℝ) : Prop :=
  PT4.Red.Poly a ∧ (∀ t, ∀ k : ℕ, col N1 X t.val = k → a t = pt (k : ℝ)) ∧
    ∀ i : ι, ∃ f g : Fin 3 → ℝ, ∀ t r, PT4.Cls.okc N1 M1 c X C t r → 0 ≤ PT4.Arith.aff f (a t) + PT4.Arith.aff g (pt (r.val : ℝ)) ∧
      (PT4.Arith.aff f (a t) + PT4.Arith.aff g (pt (r.val : ℝ)) = 0 ↔ (C i).F (col N1 X t.val) (r.val : ℝ) = 0)

/-- ALL FACTS ON THE POLYTOPE OF ONE SYSTEM that the engine uses: a chart, a polytope, the coordinates, and the two directions of the completion -/
theorem SysZ.facts [Finite ι] (h : SysZ N1 M1 X C) (hc : X.card = c) : Chart (PT4.Cls.gv N1 M1 c X C) (PT4.Cls.Qc N1 M1 c X C hc) ∧ PU6.IsPolytope (PT4.Cls.Qc N1 M1 c X C hc) ∧
    (∀ L : Subfield ℝ, (∀ x ∈ X, x ∈ L) → ∀ v l, PT4.Cls.Qc N1 M1 c X C hc v l ∈ L) ∧
    ∀ {κ : Type} [Fintype κ] (w : κ → Fin 4 → ℝ) (σ : PT4.Cls.VV ι N1 M1 c ≃ κ),
      (PU6.IsCombIso (PT4.Cls.Qc N1 M1 c X C hc) w σ → ∃ F a Ψ, CapC N1 M1 c X C a ∧ Forms N1 M1 c X C (fun v => w (σ v)) F a Ψ) ∧
      ∀ F Ψ, Forms N1 M1 c X C (fun v => w (σ v)) F (fun t => pt (col N1 X t.val)) Ψ → PU6.IsProjIso (PT4.Cls.Qc N1 M1 c X C hc) w σ := by
  subst hc
  have ic : ∀ t r v, PT4.Cls.Incc N1 M1 X.card X C t r v ↔ Inc N1 M1 X C t r v := by
    rintro t r (i | j | d)
    · exact Iff.rfl
    · exact Iff.rfl
    · simp only [PT4.Cls.Incc, PT4.Cls.EE_cap]; exact Iff.rfl
  have oc := fun t r => PT4.Cls.okc_iff (M1 := M1) (C := C) (X := X) (N1 := N1) t r
  refine ⟨?_, h.exist.poly, h.coord, fun {κ} _ w σ => ⟨fun hσ => ?_, fun F Ψ hF => ?_⟩⟩
  · have e : PT4.Cls.gv N1 M1 X.card X C = vec N1 M1 X C := funext PT4.Cls.gv_vec
    rw [e]; exact h.chart
  · obtain ⟨F, a, Ψ, h1, h2, h3⟩ := PT4.Cls.first h.layout h.exist (fun k x hx e => (h.hX x hx).2.2 k (by exact_mod_cast e)) (CapC N1 M1 X.card X C)
      (fun a pa ha hcap => ⟨pa, ha, fun i => (hcap i).imp fun f => Exists.imp fun g k t r o => k t r ((oc t r).1 o)⟩) w σ hσ
    exact ⟨F, a, Ψ, h1, fun t r o => ⟨fun v => (h2 t r ((oc t r).1 o) v).imp_right fun k => k.trans (ic t r v).symm, h3 t r ((oc t r).1 o)⟩⟩
  · exact PT4.Cls.finish h.layout h.exist w σ F Ψ (fun t r o v => ((hF t r ((oc t r).2 o)).1 v).imp_right fun k => k.trans (ic t r v)) fun t r o => (hF t r ((oc t r).2 o)).2

theorem gv_emb (a : PT4.Cls.VV Empty N1 M1 c) : PT4.Cls.gv N1 M1 c X C (emb a) = PT4.Cls.gv N1 M1 c X noc a := by
  rcases a with i | j | e | d
  · rfl
  · rfl
  · exact e.elim
  · rfl

/-- a chart of the polytope gives a projective equivalence of the host with the vertices of the host -/
theorem host_proj (hg : Good N1 X) (hc : X.card = c) {P : PT4.Cls.VV ι N1 M1 c → Fin 4 → ℝ} (h : Chart (PT4.Cls.gv N1 M1 c X C) P) :
    PU6.IsProjIso (PT4.Cls.Qc N1 M1 c X noc hc) (fun a => P (emb a)) (Equiv.refl _) := by
  have k := h.comp emb
  simp only [gv_emb] at k
  exact ((SysZ.ofOld (host hg)).facts hc).1.proj k

end

end PT4.Fg
