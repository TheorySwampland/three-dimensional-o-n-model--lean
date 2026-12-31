module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Scalar.Law

/-! Changing length units on compact positive future tests.
The transported test is measured at the inverse length in the
original field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Scalar.Test

open Critical Critical.Interaction Filter MeasureTheory Real Set
open Planar.Recovery.Plane (space future)
open Projection (Inside)
open Disk (stretch stretch_apply stretch_inside scaleField scale_keeps scale_component)

variable {Q : FieldLaw 2} {c Δ s : ℝ} (a : Test Q c) (hd : Scales Q Δ) (hs : 0 < s)

theorem stretch_value (Δ : ℝ) (w : Field 2) :
    Level.value c (stretch Δ hs a.f) w = Level.value c a.f ((scaleField Δ hs).symm w) := by
  change c * w (componentTest 0 (stretch Δ hs a.f)) =
    c * w (Disk.scaleTest Δ (inv_pos.mpr hs) (componentTest 0 a.f))
  rw [scale_component]
  simp only [inv_inv]

theorem stretched (Δ : ℝ) : Inside future (stretch Δ hs a.f) :=
  stretch_inside Δ hs (fun x hx => pos_of_mul_pos_right (show 0 < s*x 0 from hx) hs.le) a.inside

def resize : Test Q c where
  f := stretch Δ hs a.f
  support := (a.stretched hs Δ).1
  positive x := mul_nonneg (inv_nonneg.mpr (Real.rpow_nonneg hs.le _)) (a.positive (s • x))
  upper _ hx := (a.stretched hs Δ).2 hx
  finite := by
    simp only [stretch_value]
    exact a.finite.comp_measurePreserving (scale_keeps hd hs).symm.preserving

theorem resize_wave : (a.resize hd hs).wave = (scale_keeps hd hs).symm.act a.wave := by
  rw [wave,wave,expVector,expVector,Keeps.act_project]
  let k := (scale_keeps hd hs).symm
  refine congrArg _ (Lp.ext ?_)
  filter_upwards [lift_ae (a.resize hd hs).finite,k.lift_ae (Level.lift a.finite),
    k.preserving.quasiMeasurePreserving.ae_eq_comp (lift_ae a.finite)] with y h₁ h₂ h₃
  rw [h₁,h₂,h₃]
  exact congrArg (fun t : ℝ => (exp t : ℂ)) (a.stretch_value hs Δ y)

theorem ext {a b : Test Q c} (h : a.f = b.f) : a = b := by
  cases a
  cases b
  cases h
  rfl

theorem one : a.resize hd one_pos = a := by
  refine ext (SchwartzMap.ext fun x => ?_)
  change stretch Δ one_pos a.f x = _
  rw [stretch_apply,Real.one_rpow,inv_one,one_mul,one_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Scalar.Test
