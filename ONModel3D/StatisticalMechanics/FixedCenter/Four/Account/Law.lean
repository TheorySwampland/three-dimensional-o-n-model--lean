module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Account.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.Step

/-! Use the existing pendant-graph data, density and one-step solver.
The new estimator has the same physical target as a single sweep. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Account

open MeasureTheory LeeYang PhaseDiagram Moderate Moderate.Sweep Scan Trial
open QuantumFieldTheory.SpinField.Critical.Charge
open scoped Classical

variable {N : ℕ+} {k R m : ℕ}

namespace Setup
variable (B : Setup N k R m)

theorem strength_nonneg (j) : 0 ≤ strength (T := DyadicTorus k) B.β j := by
  rcases j with j | j
  exacts [B.pos.le, zero_le_one]

theorem load_nonneg (i) : 0 ≤ load (T := DyadicTorus k) B.h i := by
  rcases i with i | i
  exacts [le_rfl, B.window.hpos.le]

theorem valid_data : B.D.Valid :=
  valid_model B.hab (fun j => by
    rcases j with j | j
    · exact fun h => dyadic_step_ne k j.2 (left_eq_add.mp (Sum.inl_injective h))
    · exact Sum.inl_ne_inr) B.strength_nonneg B.load_nonneg fun i => by
      rcases i with i | i
      exacts [le_rfl, B.window.plane]

theorem solve : SolveBound B.D := by
  obtain ⟨ρ, floor, hρ⟩ := exists_density (s := ease B.s) B.hab B.strength_nonneg B.load_nonneg
    fun σ i hr => magnet_pos (a := B.a) (b := B.b) (dyadicProjection k) B.pos.le B.window.hpos σ hr i
  exact solve_bound B.valid_data hρ fun _ _ hκ _ hF _ hε =>
    exists_step B.valid_data hρ hκ hF hε

theorem variance_eq :
    (∫ z, (B.test.target z - ∫ y, B.test.target y ∂B.D.law)^2 ∂B.D.law) =
      covariance B.H (square B.c) (square B.c) := by
  let V := pendants B.β (dyadicProjection k) B.s B.h B.hab B.P.order B.axes 0 0
  have hv : B.test.target = fun z => ∑ i, (V.height i z)^2 := by
    funext z
    rw [Test.target, ← Equiv.sum_comp B.P.order]
    rfl
  rw [hv]
  exact variance_pendants B.hab (dyadicProjection k) B.P.order B.axes ⟨B.hca, B.hcb⟩ rfl

end Setup

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Account
end
