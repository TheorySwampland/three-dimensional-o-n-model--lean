module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Window.Mass

/-! The actual angular readout defines a uniformly bounded
state. Its vacuum overlap is exactly its squared norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Gibbs.Window

open Split (Mask Core Base Outer separate paste radial density rim trial readings actual)
open Cross.Plane (State value agrees)

variable {n : ℕ} (S : Mask h) (hn : h ≤ n)

open CenterPlane (observed_le)
open Stiffness.Markov (stronglyMeasurable_of_dependsOn)

def signal : State := project0 (observable (readout S hn))

theorem signal_value :
    value (signal S hn) =ᵐ[vacuum] observable (readout S hn) :=
  (projected _).trans (Filter.EventuallyEq.of_eq
    (condExp_of_stronglyMeasurable (observed_le _ _)
      (stronglyMeasurable_of_dependsOn (on_plane _)) (Wall.integrable _)))

theorem signal_test (w : State) :
    ⟪signal S hn,w⟫_ℝ =
      ∫ σ, readout S hn (coord n σ) * value w σ ∂vacuum :=
  Disk.test _ _

theorem signal_norm :
    ‖signal S hn‖^2 = ⟪signal S hn,origin⟫_ℝ := by
  rw [real_inner_comm]
  rw [← Cross.Plane.norm]
  refine Eq.trans ?_ ((mass S hn).trans (left_origin _).symm)
  exact integral_congr_ae ((signal_value S hn).mono fun _ he => congrArg (· ^ 2) he)

theorem signal_bound : ‖signal S hn‖ ≤ 1 := by
  have he := (signal_norm S hn).le.trans
    ((le_abs_self _).trans (abs_real_inner_le_norm ..))
  rw [origin_norm,mul_one] at he
  nlinarith only [he]

end Gibbs.Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
