/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.NamelessSpaces.GlueDatF

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # Nameless spaces: every homeo

An extract: this file holds only a part of the declarations of a larger file. -/

open Module Matrix PT4.Ari

set_option linter.unusedSectionVars false

namespace PL.N2

open PT4.Fp (Reg)

open PT4.G (Cls Real cl)

open PU6 (IsPolytope IsFace IsCombIso IsProjIso)

section

variable {m n : ℕ} {G V : Type} [Group G] [Fintype G] [MulAction G V] [Fintype V] {E0 H0 : Finset (MvPolynomial (Fin n) ℚ)} [MulAction G (Basic E0 H0)]

variable {X : Basic E0 H0 → V → Fin (m + 1) → ℝ} {V0 : Set V} {ρ : G →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ}

/--
SOURCE. "Every realization w of P is equivalent to P_y for exactly one y ∈ S", and Lemma 3.7 (`lem:homeo`):
"The map Θ : 𝓜(P) → S with Θ([w]) = y for w ~ P_y is a homeomorphism, and Θ(s(g)c) = g Θ(c)."
HAND PROOF. Lemma `lem:star` gives the vectors `a^r_l`, `κ` and `ε` (`Gl.dat_ex`: the cuts of the paper, written with the names of the facets and of the edges, are the cuts of that lemma) and, for each `N`, hosts with at least `N` vertices at one vertex of each orbit of `V₀` (`Gl.hostSys_ex`).
The polytopes `P_y` have the printed table of vertices and facets by the glue theorem (`Gl.glued_ex`). Then `every_realization` and `realization_space_homeo` apply.
FIDELITY. The order of the choices is that of the paper: first the cuts `D`, then the number `N`, then the hosts `H`, then `P_y`. The statement holds for the cuts of `D` with every system of hosts and every family `P_y` with the printed table, and such hosts and such a family exist. `m ≥ 3` is `d ≥ 4`; `S` is a closed non-empty basic set
over ℚ (the closed model of Section "Reductions"); `ω = 40` as printed. `C`: the G-carrier; `nf`: no reflection in `G` has a fixed point on `S`; `hn`: `|gy| = |y|`; `ga`: `G` acts on `S` by functions regular over ℚ; `ρr`: the entries of the matrices of `G` are regular over ℚ on `S`. In the paper `G` permutes the coordinates of the points of `S`, which gives `hn` and `ga`,
and the entries lie in `ℚ(κ₁)`, where `κ₁` is a coordinate that is constant on `S`, which gives `ρr`. No statement of the companion paper is a hypothesis. -/
theorem every_and_homeo (hm3 : 3 ≤ m) (cl' : IsClosed (Basic E0 H0)) (hne : (Basic E0 H0).Nonempty) (C : Carrier ρ X V0) (nf : NoFix ρ (Basic E0 H0))
    (hn : ∀ (g : G) (y : Basic E0 H0), nsq (g • y).1 = nsq y.1) (ga : ∀ (g : G) i, Reg E0 H0 fun y => (g • y).1 i) (ρr : ∀ (g : G) i j, Reg E0 H0 fun _ => (ρ g).1 i j) :
    ∃ D : CutData G X V0, ∀ N : ℕ, Nonempty (HostSys ρ D 40 N) ∧ ∀ H : HostSys ρ D 40 N, Nonempty (Glued H) ∧ ∀ P : Glued H, ∀ y0 : Basic E0 H0,
      (∀ w : Real (P.P y0), ∃! y, IsProjIso (P.P y) w.1 (Equiv.refl _)) ∧
      ∃ Θ : Cls (P.P y0) ≃ₜ Basic E0 H0, (∀ (w : Real (P.P y0)) (y : Basic E0 H0), IsProjIso (P.P y) w.1 (Equiv.refl _) → Θ (cl w) = y) ∧
        ∀ (g : G) (c : Cls (P.P y0)), Θ (PT4.W10.act (PT4.G.comb_symm (sg_comb C P hn g y0)) c) = g • Θ c := by
  obtain ⟨T⟩ := Gl.dat_ex hm3 cl' hne C nf hn ga
  exact ⟨T.D, fun N => ⟨Gl.hostSys_ex T N, fun H => ⟨Gl.glued_ex C nf hn ga ρr T H, fun P y0 => ⟨every_realization C nf hn P y0, realization_space_homeo C nf hn P y0⟩⟩⟩⟩

end

end PL.N2
