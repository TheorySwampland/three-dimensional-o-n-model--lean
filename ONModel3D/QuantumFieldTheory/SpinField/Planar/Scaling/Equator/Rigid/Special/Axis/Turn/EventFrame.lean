module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Turn.Event
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Turn.Frame
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Algebra.Module.Equiv.Prod
import Mathlib.Tactic.Ring

/-! The shifted wedge frame on event coordinates, with its volume and Fourier phase. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Turn

open Critical.Rotation (EnergyPoint Plane)
open UniqueCFT.Cap UniqueCFT.Geometry.Wedge UniqueCFT.Geometry.Pulse
open UniqueCFT.GNS.Spectrum MeasureTheory Real
open scoped ContDiff

private def eventOffset (t : ℝ) : Event := (t/2, WithLp.toLp 2 ![-(t/2),0])

private def eventRotation (θ : ℝ) : Event ≃L[ℝ] Event :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (spin θ).toContinuousLinearEquiv

/-- Shift the first null origin and then turn the spatial plane. -/
def eventFrame (t θ : ℝ) : Event ≃ₜ Event :=
  (Homeomorph.addRight (eventOffset t)).trans (eventRotation θ).toHomeomorph

theorem eventFrame_apply (t θ : ℝ) (p : Event) :
    eventFrame t θ p = (p.1 + t/2, spin θ (p.2 + WithLp.toLp 2 ![-(t/2),0])) := by
  unfold eventFrame eventOffset eventRotation
  rfl

private theorem eventFrame_inverse_apply (t θ : ℝ) (p : Event) :
    (eventFrame t θ).symm p = (eventRotation θ).symm p + -(eventOffset t) := by
  unfold eventFrame
  rfl

theorem eventFrame_preserving (t θ : ℝ) : MeasurePreserving (eventFrame t θ) volume volume := by
  let : (volume : Measure Event).IsAddRightInvariant := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hrot : MeasurePreserving (eventRotation θ) volume volume := by
    change MeasurePreserving (Prod.map (id : ℝ → ℝ) (spin θ)) volume volume
    exact (MeasurePreserving.id volume).prod (spin θ).measurePreserving
  change MeasurePreserving ((eventRotation θ) ∘ fun p => p + eventOffset t) volume volume
  exact hrot.comp (measurePreserving_add_right volume (eventOffset t))

theorem eventFrame_inverse_smooth (t θ : ℝ) : ContDiff ℝ ∞ (eventFrame t θ).symm := by
  rw [show ⇑(eventFrame t θ).symm = (fun p => (eventRotation θ).symm p + -(eventOffset t))
    from funext (eventFrame_inverse_apply t θ)]
  exact ((eventRotation θ).symm : Event →L[ℝ] Event).contDiff.add contDiff_const

theorem eventFrame_origin (t θ : ℝ) (p : Event) (z : EnergyPoint) :
    origin (eventFrame t θ p) z = null t (pull θ z) + origin p (pull θ z) := by
  rw [eventFrame_apply]
  simp [origin,null,pull,NonGaussian.Harmonic.Spectrum.rotate,spin_zero,spin_one,
    spin_symm_apply,PiLp.add_apply]
  ring

theorem eventFrame_location (t θ : ℝ) (p : Event) :
    Margin.location 0 (eventFrame t θ p) = frame t θ (Margin.location 0 p) := by
  rw [eventFrame_apply,frame_apply]
  have hshift : Margin.location 0 p - (t,0,0) =
      ofSpaceTime (p.1+t/2) (p.2 0-t/2) (p.2 1) := by
    ext <;> simp [Margin.location,ofSpaceTime]
    ring
  rw [hshift,rotate,SpatialRotation.coordinates,rotation_apply,Circle.coe_exp,
    Complex.mul_im,Complex.mul_re,Complex.exp_ofReal_mul_I_im,Complex.exp_ofReal_mul_I_re,cos_neg,sin_neg]
  simp [Margin.location,time,position,ofSpaceTime,spin_zero,spin_one,PiLp.add_apply]
  exact ⟨by ring, by ring, by ring⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Turn
end
