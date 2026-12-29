module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Recovery.Window
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Stationary.Lattice
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Recover one oriented source on the entire magnetic cluster set.
The sign chosen by the annular readings is shared by all mixed words. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Recovery

open Critical MeasureTheory NonGaussian

theorem Annular.source {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0) (hw : Equator.Rigid.Measured ν S p)
    (ha : Annular ν hS p) : Bond.AnnularSource ν hS p := by
  refine (Bond.Stationary.observed hν hp hw ?_).source hν hp Current.bounded_twist
  intro Q hQ
  obtain ⟨u,h,ht⟩ := ha Q hQ
  exact ⟨u,h,(window_iff hν hp hw h).mp ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Recovery
end
