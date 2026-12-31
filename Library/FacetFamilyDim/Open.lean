/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FacetFamilyDim.Win
public import Library.FacetEveryDimension.Open
public import Library.FacetEveryDimension.Thin

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
THE STRICT CONDITIONS ARE OPEN, and the window list in R^m (`pt_of_og`, `lA_at`).

Notes on the statements. For every r. No cited theorem.

=== STATEMENTS
* absE, lA_at, pt_of_og : Here d = r + 4 and the vectors are in R^(r+5), for any r >= 0. The regular window list is the list of the abstract window (`absE`), and its forms at a star are the listed vectors (`lA_at`, `pt_of_og`).
* lA_eq : The list `lA` is the window list
-/

/-! # Facet family dim: open

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix Filter Topology

namespace PT4.Fdm.W

open PT4.Dm PT4.Dm.W

open PT4.Dim (F5 FF Ix one)

section

variable {r nb : ℕ} {I V J : Type}

noncomputable def coE (θ : FF r ≃ₗ[ℝ] EV (r + 5)) (d : Pd r J) (A : Dat r J nb) (k : Kc r I V J A) (H : J → ℝ) : EV (r + 5) := θ (wv d A (fun j => H j - (d.v j : ℝ) ^ 2) (fun _ => 0) k.1)

variable {θ : FF r ≃ₗ[ℝ] EV (r + 5)} {d : Pd r J} {q : J → V ⊕ I} {A : Dat r J nb} {W Δ B : ℕ}

/-- the list `lA` is the window list -/
theorem lA_eq (g : V ⊕ I → EV (r + 5)) (x : Kc r I V J A ⊕ (V ⊕ I)) : lA (htE θ d) q (coE θ d A) g x = θ (wl d q A (fun c => θ.symm (g c)) (em A x)) := by
  rcases x with k | c
  · exact congrArg θ (core_dep k.2 fun _ _ => rfl)
  · show g c = θ (θ.symm (g c)); rw [LinearEquiv.apply_symm_apply]

theorem absE : Abs (θ (one, 0)) (bE θ) (pnE θ d) (htE θ d) (coE (I := I) (V := V) θ d A) where
  po j Z := by rw [pnE_dot, LinearEquiv.symm_apply_apply]; exact pnt_one _ _ _
  pc j := by
    refine continuous_pi fun a => ?_
    show Continuous fun Z => d.pin j Z (θ.symm (Pi.single a 1))
    have e : (fun Z => d.pin j Z (θ.symm (Pi.single a 1))) = fun Z => d.pin j 0 (θ.symm (Pi.single a 1)) + Z * (θ.symm (Pi.single a 1)).1 4 := funext fun Z => pin_Z d j Z _
    rw [e]; fun_prop
  hi j g Z h := by rw [bE_dot] at h; rw [pnE_dot]; exact hgt_iff d j h Z
  hc j g h := by rw [bE_dot] at h; exact hgt_at d j (sm_c θ).continuousAt h.ne'
  cc k := by
    have c : Continuous fun H : J → ℝ => fun j => H j - (d.v j : ℝ) ^ 2 := by fun_prop
    exact (th_c θ).comp (wv_c.comp c)

/-- the table of the pins on the whole list -/
theorem pt_of_og (sep : ∀ j j', j ≠ j' → 3 ≤ |d.u j - d.u j'|) (s01 : ∀ j i, 0 < d.s j i ∧ d.s j i < 1) (P : Par d A W Δ B) {g : V ⊕ I → EV (r + 5)} (h : OG θ d q Δ g) :
    PT (bE θ) (pnE θ d) (htE θ d) (coE θ d A) q (fun j (k : Kc r I V J A) => Tab d q A j k.1) g where
  b0 j := by rw [bE_dot]; exact h.b _
  k j k := by
    have := pin_tab (C := V ⊕ I) (q := q) (g := fun _ => 0) sep s01 P (D := fun j => d.hgt j (θ.symm (g (q j))) - (d.v j : ℝ) ^ 2) h.h j k.2
    rw [sub_add_cancel] at this
    rw [pnE_dot]
    unfold coE; rw [LinearEquiv.symm_apply_apply]
    exact this
  c j c := by
    rw [pnE_dot]
    by_cases k : c = q j
    · have : d.pin j (hA (htE θ d) q g j) (θ.symm (g c)) = 0 := by rw [k]; exact (hgt_iff d j (h.b (q j)) _).1 rfl
      exact ⟨this.ge, fun _ => k, fun _ => this⟩
    · have := h.p j c k
      exact ⟨this.le, fun e => absurd e this.ne', fun e => absurd e k⟩

/-- the list is a continuous function of the vectors -/
theorem lA_at [Finite I] [Finite V] {g1 : V ⊕ I → EV (r + 5)} (h : ∀ c, 0 < (θ.symm (g1 c)).1 4) : ContinuousAt (fun g => lA (htE θ d) q (coE (I := I) (V := V) θ d A) g) g1 := by
  have cH : ContinuousAt (fun g : V ⊕ I → EV (r + 5) => hA (htE θ d) q g) g1 := continuousAt_pi.2 fun j => hgt_at d j ((sm_c θ).continuousAt.comp (continuous_apply (q j)).continuousAt) (h (q j)).ne'
  refine continuousAt_pi.2 fun x => ?_
  rcases x with k | c
  · exact ((absE (I := I) (V := V) (θ := θ) (d := d) (A := A)).cc k).continuousAt.comp cH
  · exact (continuous_apply c).continuousAt

end

end PT4.Fdm.W
