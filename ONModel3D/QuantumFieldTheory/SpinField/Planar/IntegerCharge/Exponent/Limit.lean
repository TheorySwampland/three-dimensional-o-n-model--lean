module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Magnetic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Floor.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Gap.Compare
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Gap.Record
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Gap.Block
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Log.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample.Test
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample.Four
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Continuum

/-! The fixed-gap experiment first propagates a local record to every
scale. The second reading of the same experiment has bounded additive
defect. Its slope therefore also prices two independent collisions. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent

open NonGaussian Scaling Scaling.Collision Filter

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}

/-- Keep the bounded error for each fixed gap in addition to the
uniform exponent error for large ratios. -/
theorem Magnetic.charge_law (h : Magnetic ν S z μ Δ) :
    ∃ α : ℝ, 0 < α ∧ 2 * Δ + α ≤ 3/2 ∧
      RatioExponent ν α ∧ TwoPointExponent ν (2 * Δ + α) ∧ FusionBounds μ α ∧
      Log.Fixed (Log.excess ν) α := by
  obtain ⟨H,hH,hs⟩ := Gap.select h
  obtain ⟨_,_,hw⟩ := hs 1
  have htest := Sample.test (Sample.estimates h Gap.initial hH)
  have hc := Gap.compare h (hw.mono fun _ hi => hi.1) htest
  obtain ⟨K,hK,hfull⟩ := Gap.complete h hs hc
  have he := Sample.estimates h Collision.Fusion.Slope.base hK
  have hp := Gap.profile h hfull (Sample.test he)
  obtain ⟨α,hf,ha,hd,hr,hy⟩ := h.exponent h.chargeFloor hp
  exact ⟨α,ha,hd,hr,hy,h.fusionBounds ha (Sample.four h hfull he ha hf),hf⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent
