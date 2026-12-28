module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Main
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Twist
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Magnetic

/-!
# Consequences of the twist estimate for the stress construction

The same twist bound supplies the comparison of several boxes, the
magnetic one-arm estimate and the comparisons on both sides of a
deleted neighborhood.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
    {G : ScalarStressKernel 2 (Fin 2)} {T : Insertion} {D : Calibration}

theorem wall_of_twist (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    WallComparison ν := by
  obtain ⟨C, hC, hc⟩ := WallGate.cost_inner ht
  exact WallGate.wallComparison_of_cost hν ⟨C, hC, eventually_atTop.mpr ⟨2, hc⟩⟩

theorem spin_of_twist (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist) :
    SpinPrediction z :=
  spinPrediction hν hS h (oneArmPrediction hν ht)

theorem exterior_of_twist (hν : IsFreeBoundaryState betaChi ν)
    (ht : Current.BoundedTwist) (hD : Calibrated ν Δ B z D) {ε C H : ℝ} (hε : 0 < ε)
    (hf : ∀ c, FiniteComparison ν Δ c ε C) (hs : ∀ c, TemplateStart ν Δ B z c ε H)
    (a : ℕ → Spacing) (ha : Vanishing a) (w : Width) (hw : Fits D a w)
    (n : ℕ) : ContactGrid.ExteriorComparison ν Δ B z D a (fun _ => w) n := by
  obtain ⟨A, hA, hc⟩ := WallGate.cost_inner ht
  exact ContactGrid.exteriorComparison_of_cost hν ⟨A, hA, eventually_atTop.mpr ⟨2, hc⟩⟩
    (WallGate.cost_outer ht) ha (hD.tensorPrediction hε hf hs ha (fun _ => hw)) n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
