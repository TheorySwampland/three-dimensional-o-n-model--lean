module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Scalar.Circle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Scalar.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Scalar.Shift

/-! Reflecting a compact reading in the internal spin space
commutes with the Euclidean motions on scalar waves, including
the disk chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Scalar.Test

open Critical Critical.Interaction Filter MeasureTheory Real Set
open Planar.Recovery.Plane (space)
open Level.Even.Sign (antipode)
open Disk (circleTest lawCircle shiftKeeps scale_keeps)

variable {Q : FieldLaw 2} {c Δ θ s : ℝ} (a : Test Q c) (k : Keeps Q antipode)
    (d : Law Q c Δ) (w : ℂ) (hs : 0 < s)

theorem minus_value (f : RealTest) (w : Field 2) :
    Level.value (-c) f w = -Level.value c f w := by
  simp [Level.value]

theorem reflected (f : RealTest) (w : Field 2) :
    Level.value (-c) f w = Level.value c f (antipode w) := by
  change -c*w (componentTest 0 f) = c*(-w (componentTest 0 f))
  rw [neg_mul,mul_neg]

def reverse : Test Q (-c) where
  f := a.f
  support := a.support
  positive := a.positive
  upper := a.upper
  finite := by
    simp only [reflected]
    exact a.finite.comp_measurePreserving k.preserving

theorem reverse_wave : (a.reverse k).wave = k.act a.wave := by
  rw [wave,wave,expVector,expVector,Keeps.act_project]
  refine congrArg _ (Lp.ext ?_)
  filter_upwards [lift_ae (a.reverse k).finite,k.lift_ae (Level.lift a.finite),
    k.preserving.quasiMeasurePreserving.ae_eq_comp (lift_ae a.finite)] with y h₁ h₂ h₃
  rw [h₁,h₂,h₃]
  exact congrArg (fun t : ℝ => (exp t : ℂ)) (reflected a.f y)

theorem reverse_offset (hc : Stress.ConformalLaw Q Δ) (w : ℂ) :
    k.act (a.offset hc w).wave = (shiftKeeps hc w).symm.act (k.act a.wave) := by
  rw [← reverse_wave,← reverse_wave,← offset_wave _ hc w]
  rfl

theorem reverse_resize (hd : Scales Q Δ) (hs : 0 < s) :
    k.act (a.resize hd hs).wave = (scale_keeps hd hs).symm.act (k.act a.wave) := by
  rw [← reverse_wave,← reverse_wave,← resize_wave _ hd hs]
  rfl

theorem reverse_circle :
    lawCircle d.scales d.conformal d.plane w hs (k.act a.wave) =
      k.act (a.circle d w hs).wave := by
  rw [← reverse_wave,← reverse_wave]
  have ht := Disk.related_reading d.scales d.conformal d.plane d.unit w hs a.inside
  refine ht.project (f := fun t => (exp (-t):ℂ))
    (Complex.continuous_ofReal.measurable.comp measurable_neg.exp) ?_ ?_
  · refine (lift_ae (a.reverse k).finite).trans ?_
    filter_upwards [reading_ae d.unit a.f] with y hy
    rw [Function.comp_apply,hy]
    exact congrArg (fun t : ℝ => (exp t : ℂ)) (minus_value a.f y)
  refine (lift_ae ((a.circle d w hs).reverse k).finite).trans ?_
  filter_upwards [reading_ae d.unit (a.circle d w hs).f] with y hy
  rw [Function.comp_apply]
  exact congrArg (fun t : ℝ => (exp t : ℂ))
    ((minus_value (c := c) (a.circle d w hs).f y).trans (congrArg Neg.neg hy.symm))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Scalar.Test
