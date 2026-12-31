module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Scalar.Law

/-! Circle reflection moves every compact positive scalar
generator to another such generator, with the correct Jacobian
factor for its density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Scalar.Test

open Critical Critical.Interaction Filter MeasureTheory Real Set
open Planar.Recovery.Plane (space project vacuum future past halfSpace recordSpace)
open Disk (circleTest circleTest_apply circleTest_inside lawCircle)

variable {Q : FieldLaw 2} {c Δ s : ℝ} (a : Test Q c) (d : Law Q c Δ) (w : ℂ) (hs : 0 < s)

theorem circle_window (Δ : ℝ) : Collision.Window (circleTest Δ w hs a.f) := by
  refine ⟨(circleTest_inside Δ w hs a.inside).1,fun x => ?_⟩
  rw [circleTest_apply Δ w hs a.inside]
  exact mul_nonneg (Real.rpow_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) _) (a.positive _)

def circle : Test Q c where
  f := circleTest Δ w hs a.f
  support := (a.circle_window w hs Δ).1
  positive := (a.circle_window w hs Δ).2
  upper _ hx := (circleTest_inside Δ w hs a.inside).2 hx
  finite := d.mem (a.circle_window w hs Δ)

theorem circle_wave :
    lawCircle d.scales d.conformal d.plane w hs a.wave = (a.circle d w hs).wave := by
  have ht := Disk.related_reading d.scales d.conformal d.plane d.unit w hs a.inside
  refine ht.project (f := fun t => (exp t:ℂ))
    (Complex.continuous_ofReal.measurable.comp measurable_exp) ?_ ?_
  · exact (lift_ae a.finite).trans (((reading_ae d.unit a.f).fun_comp
      (fun t => (exp t : ℂ))).symm)
  exact (lift_ae (a.circle d w hs).finite).trans
    (((reading_ae d.unit (circleTest Δ w hs a.f)).fun_comp (fun t => (exp t : ℂ))).symm)

theorem circle_twice :
    lawCircle d.scales d.conformal d.plane w hs (a.circle d w hs).wave = a.wave := by
  rw [← circle_wave,Disk.lawCircle_twice]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Scalar.Test
