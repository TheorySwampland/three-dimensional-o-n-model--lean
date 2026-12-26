module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Log.Profile
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Log.Fixed
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Log.Ratio
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Log.Dimension
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Axis.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Magnetic.Record

/-! A single profile for the dyadic excess determines the exponent for
arbitrary lattice radii, all spatial directions, and each fixed width
ratio in the continuum limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent

open NonGaussian Scaling Scaling.Collision

theorem Magnetic.exponent {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Δ : ℝ} (h : Magnetic ν S z μ Δ) (hf : ChargeFloor ν)
    (hp : Log.Profile (Log.excess ν)) :
    ∃ α : ℝ, Log.Fixed (Log.excess ν) α ∧ 0 < α ∧ 2 * Δ + α ≤ 3/2 ∧
      RatioExponent ν α ∧ TwoPointExponent ν (2 * Δ + α) := by
  obtain ⟨α,ha⟩ := hp.fixed
  have he := ha.approx
  have hc := Log.charge_approx h.mass he
  have hw := Log.positive h.free he
  exact ⟨α, ha, hw, Log.dimension hf hc, Log.ratio h.free h.mass he,
    Axis.exponent h.free (by linarith only [h.lower,hw]) hc⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent
