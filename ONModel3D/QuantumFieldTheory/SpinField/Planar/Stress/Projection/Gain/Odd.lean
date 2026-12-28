module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Central
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Cross

/-!
# The strict odd gain from magnetic recovery on a single box

The finite signed-polynomial test, the odd projection, the sixth-moment
upgrade and the closed-shell transfer all use the same free state.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement

open Critical NonGaussian MeasureTheory Filter
open Shell (mirror mirror_nonneg)
open scoped Topology ENNReal


variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem oddGain_of_singleBox (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hs : Report.SingleBox ν) :
    ∃ ε C : ℝ, 0 < ε ∧ ε < 1/2 ∧ 0 < C ∧ OddGain ν ε C := by
  have hd := Shell.detects hν ht
  obtain ⟨ε,hε,hε',hm⟩ := Fold.strict hν ht hd
  obtain ⟨C,hC,h⟩ := Report.gain_of_axial hν ht hd hε hε' (hs.approximation hν ht) hm
  exact ⟨ε,C,hε,hε',hC,h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement
end
