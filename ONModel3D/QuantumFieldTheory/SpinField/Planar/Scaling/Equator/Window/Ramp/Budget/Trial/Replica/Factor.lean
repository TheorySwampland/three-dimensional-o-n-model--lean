module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint.Basic

/-! Averages over fair answers of finitely many replicas factor over the
tags. The answers at distinct tags are independent, and only finitely many
tags occur, so each factor is a finite average at one tag. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Replica

open MeasureTheory Filter Finset StatisticalMechanics
open Magnetic Magnetic.Joint
open scoped ENNReal Topology

theorem factor (A : Finset Tag) {k : ℕ} (ω : Fin k → Channel.Field) :
    (∫ y, ∏ i, Signs.product A y (ω i) ∂bits) =
      ∏ j ∈ A, ∫ z, ∏ i, Signs.raw j (ω i) z ∂fair := by
  let g (j : ↥A) (z : Relay.Bit) : ℝ := ∏ i, Signs.raw j.val (ω i) z
  have he (y : Tag → Relay.Bit) :
      (∏ i, Signs.product A y (ω i)) = ∏ j : ↥A, g j (A.restrict y j) := by
    simp only [Signs.product]
    rw [Finset.prod_comm]
    exact (prod_coe_sort A fun j => ∏ i, Signs.raw j (ω i) (y j)).symm
  simp only [he]
  rw [integral_restrict_infinitePi (μ := fun _ : Tag => fair) (s := A)
    (f := fun x : ↥A → Relay.Bit => ∏ j, g j (x j))
    (measurable_of_finite _).aestronglyMeasurable, integral_fintype_prod_eq_prod]
  exact prod_coe_sort A fun j => ∫ z, ∏ i, Signs.raw j (ω i) z ∂fair

private theorem continuous_raw (j : Tag) (z : Relay.Bit) :
    Continuous fun σ : Channel.Field => Signs.raw j σ z :=
  continuous_const.add ((continuous_const.mul (Signs.continuous_leg j 0)).add
    (continuous_const.mul (Signs.continuous_leg j 1)))

theorem continuous_factor (A : Finset Tag) (k : ℕ) :
    Continuous (fun ω : Fin k → Channel.Field => ∫ y, ∏ i, Signs.product A y (ω i) ∂bits) := by
  simp only [factor, integral_fair]
  refine continuous_finsetProd A fun j _ => (continuous_finsetSum _ fun z _ => ?_).div_const 4
  exact continuous_finsetProd _ fun i _ => (continuous_raw j z).comp (continuous_apply i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Replica
end
