module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Heated
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Amplify

/-! Both sides of the actual heated cut follow from the uniform bound
on the critical cylinder curvature. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal

open Critical Filter Infrared NonGaussian

/-- The same pinning cost works at every physical radius on all
sufficiently large rows of the given heated realization. -/
theorem HeatedLimit.pinning {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    {T : ℕ → ℝ} {q : ℝ} {u : ℕ → ℕ} {Q P : FieldLaw 2}
    (h : HeatedLimit ν S p T q u Q P) (hS : IsRawField S) (hT : Tendsto T atTop atTop)
    (hq : 0 < q) (hB : Current.BoundedTwist) :
    ∃ C > (0 : ℝ), ∀ s : ℝ, 1 ≤ s → ∀ᶠ i in atTop,
      Pinning (h.lattice hS i).β ((h.lattice hS i).radius s) C := by
  obtain ⟨C, hC, hc⟩ := Stress.Fixed.Construction.WallGate.heatedPinning hB
  refine ⟨C, hC, fun s hs => ?_⟩
  filter_upwards [h.strict.tendsto_atTop.eventually
    (eventually_temperature_mem NonGaussian.Threshold.betaChi_pos hT hq)] with i hi
  exact hc _ hi.1.le hi.2.le _ ((h.lattice hS i).radius_pos hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal
