module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Mirror.Image
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Mirror.Widen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector.Peak

/-! Both outward transfer estimates from the one-plane exterior
bounds and the susceptibility record estimate. A later summable
budget permits a gap chosen separately in each physical space. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Mirror

open Critical MeasureTheory NonGaussian
open Length.Remote (Peaks)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {S : LatticeFamily} {f : RealTest} {s : Set ℝ} {K M α : ℝ} {L : ℕ}

theorem flow (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hf : f ≠ 0) (hs : Unit.OnClusters ν S f s)
    (he : ∀ e ∈ s, e < 11/4) (ht : Current.BoundedTwist)
    (ha : 0 < α) (hc : Reads ν S f s α α)
    (hp : Peaks K M L) (hK : 0 ≤ K) (hM : 0 ≤ M) (hL : 1 ≤ L) :
    ∃ (k : ℕ) (C : ℝ), 0 < C ∧ Transport.Flow ν k C :=
  Scalar.flow hν hS hf hs he ht ha (eliminates hν hS hf hs he ht ha hc)
    (hp.vector hν ht hK hM hL)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Mirror
