module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Rescale

/-! The energy marginal of the joint spectrum in the original probe normalization. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin

open Critical Collision MeasureTheory NonGaussian Set
open Critical.Rotation (EnergyPoint)

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {σ : Measure EnergyPoint}

theorem energy_marginal (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (hσ : Harmonic.Spectrum.Law (spatial Q) σ) :
    σ.map Prod.fst = axialSpectrum Q := by
  apply AxialMeasure.unique _ (physical hν hS hp hQ)
  refine ⟨?_, ?_, ?_⟩
  · exact (ae_map_iff measurable_fst.aemeasurable measurableSet_Ici).mpr
      (Harmonic.Spectrum.energy hσ.cone)
  · intro r hr
    rw [integrable_map_measure (by fun_prop) measurable_fst.aemeasurable]
    exact hσ.integrable hr
  · intro r hr
    rw [laplace, integral_map measurable_fst.aemeasurable (by fun_prop)]
    exact hσ.laplace hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin
