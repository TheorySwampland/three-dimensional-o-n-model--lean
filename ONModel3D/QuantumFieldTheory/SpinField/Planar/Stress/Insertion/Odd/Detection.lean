module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Odd.Gain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Polynomial

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial.Mirror

/-! The finite-box hypotheses feed directly into the radial odd-sector estimate. -/
open NonGaussian Fixed Fixed.Construction Scaling
open QFTInfra.Field.CorrelationFunction
open Fixed.Construction.Visible
open Fixed.Construction.Visible.Endpoint

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}


open Displacement

variable {ε : ℝ}

theorem gain_of_detection (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hs : Shell.Detects ν) (hε : 0 < ε) (hε' : ε < 1/2)
    {F : Report.Family} (ha : Report.Approximation (.axial 0) F)
    (hm : Report.Detection ν (2 + ε) (.axial 0) F) :
    Gain K Δ (2+ε) := by
  obtain ⟨A,hA,hc⟩ := Report.control hν ht (by positivity) (by linarith) ha hm
  obtain ⟨B,hB,hb⟩ := Report.wall_power ht hs hA (by positivity) hc
  exact gain_of_wall hν hS h ht hB hb

theorem gain_of_box (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hs : Shell.Detects ν) (hε : 0 < ε) (hε' : ε < 1/2)
    (ha : Report.SingleBox ν) (hm : Fold.PairDetection ν (2 + ε)) :
    Gain K Δ (2+ε) :=
  gain_of_detection hν hS h ht hs hε hε' (ha.approximation hν ht) (Fold.detection hν hm)

end Insertion.Radial.Mirror

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
