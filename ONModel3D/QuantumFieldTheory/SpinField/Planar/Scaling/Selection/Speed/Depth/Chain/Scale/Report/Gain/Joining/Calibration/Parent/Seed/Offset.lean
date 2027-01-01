module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Labelled

/-! The actual offset respects the same symmetry at and away from zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed

open Network Network.Flow Acceleration
open Support (Space)
open Turn (Paired)
open Acceleration.Bundle (Sheet)
open Recovery.Letter.Restart.Symmetry (Group3 site)
open Precision.Seed (Bare Rows along along_apply augmented correct_apply offset Small allowance)
open Precision.Count (Connected)
open scoped Classical

variable {κ A V : Type} {F : Frame κ} {u r δ H B : ℝ} {η θ : Wide}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {β : Group3 →* Equiv.Perm A}
    {J : A → V →L[ℝ] Space F (r/2) r {0}}
    {U W : A → Space F (r/2) r {0}}
    {v : Sheet Site V} {t : ℝ}
    (hv : ∀ x, v x = v 0)
    (hj : ∀ g a, Paired θ g (J a (v 0)) (J (β g a) (v 0)))
    (hu : ∀ g a, Paired θ g (U a) (U (β g a)))
    (hw : ∀ g a, Paired θ g (W a) (W (β g a)))

include hv hj hu hw in
theorem adjusted (g : Group3) (x : Site) (a : A) :
    Paired θ g (augmented (along J) (fun _ => U) (fun _ => W) t x a (t,v))
      (augmented (along J) (fun _ => U) (fun _ => W) t (site g.1 x) (β g a) (t,v)) := by
  simp only [augmented,correct_apply,along_apply,hv,offset]
  exact (hj g a).add (((subtract (hu g a) (hw g a)).smul _).smul _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed
end
