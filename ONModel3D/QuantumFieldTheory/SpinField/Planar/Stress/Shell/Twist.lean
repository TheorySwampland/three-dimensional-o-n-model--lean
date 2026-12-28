module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Arm.Stencil
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Main

/-!
# One-arm and initial wall estimates from cylinder twist
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology


open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {K : Kernel 2} {Δ B : ℝ} {μ : FieldLaw 2} {S : Scaling.LatticeFamily}
    {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}

namespace Construction

theorem oneArmPrediction (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    OneArmPrediction ν := by
  obtain ⟨_, hC, hc⟩ := WallGate.cost_inner ht
  exact Shell.oneArmPrediction_of_cost hν hC (eventually_atTop.2 ⟨2, hc⟩)

end Construction

namespace Shell

open Construction.WallGate (cost_inner cost_inner_at)
open Scaling.Thermal.Dose (arm)

/-- One cylinder scale controls all corresponding aligned central spins. -/
theorem Arm.density_at (hν : IsFreeBoundaryState betaChi ν)
    {k r : ℕ} (hk : 2 ≤ k) (hr : 5 * k ≤ r) (hr' : r ≤ 10 * k) :
    arm betaChi (box r) 0 ^ 2 ≤
      (32 * Real.exp (2 * (6 * Current.standardCurvature k)))^2 *
        NonGaussian.Threshold.boxDensity ν r :=
  Arm.density hν (cost_inner_at hk) (Real.exp_pos _) (by omega) hr hr'

theorem initial (hν : IsFreeBoundaryState betaChi ν) (hS : Scaling.IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (c : Part) : Initial Δ B z c := by
  obtain ⟨_, hC, hc⟩ := cost_inner ht
  exact initial_of_cost hν hS h hC (eventually_atTop.2 ⟨2, hc⟩) c

end Shell

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
