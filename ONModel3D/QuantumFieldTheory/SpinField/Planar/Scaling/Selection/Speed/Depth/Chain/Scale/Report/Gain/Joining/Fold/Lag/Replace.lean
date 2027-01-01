module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Pull
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Algebra
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Change.Product

/-! Apply an actual centered coordinate change to a scalar measurement. Diagonal coefficients on all lines determine the resulting series. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag

open Module WordJet PowerSeries Finset
open Selection.Path Selection.Path.Series
open scoped Classical

variable {I X : Type} [Fintype I] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (b : Basis I ℝ X)
    {R T : FormalMultilinearSeries ℝ X X}
    {f g : X → Direction}

def replace (R : FormalMultilinearSeries ℝ X X) (f : X → Direction) (x : X) : Direction :=
  Profile.ray ((Arm.represent f).comp R) x

theorem replace_path (R : FormalMultilinearSeries ℝ X X) (f : X → Direction) (x : X) :
    replace R f x = Profile.path
      (R.compContinuousLinearMap ((ContinuousLinearMap.id ℝ ℝ).smulRight x)) f := by
  ext n
  rw [replace,Profile.ray,coeff_mk,Profile.path_coeff]
  exact (Series.line_coeff _ _ _ _).symm

omit [FiniteDimensional ℝ X] in
theorem line_zero (hR : R 0 = 0) (x : X) :
    (R.compContinuousLinearMap ((ContinuousLinearMap.id ℝ ℝ).smulRight x)) 0 = 0 := by
  ext
  rw [FormalMultilinearSeries.compContinuousLinearMap_apply,hR,_root_.zero_apply,_root_.zero_apply]

theorem replace_ray (hR : R 0 = 0) (P : FormalMultilinearSeries ℝ X ℝ) (x : X) :
    replace R (Profile.ray P) x = Profile.ray (P.comp R) x := by
  ext n
  rw [replace_path,Profile.ray_path (line_zero hR x),Profile.ray,coeff_mk]
  exact Series.line_coeff _ _ _ _

theorem replace_replace (hT : T 0 = 0) (R : FormalMultilinearSeries ℝ X X)
    (f : X → Direction) (x : X) :
    replace T (replace R f) x = replace (R.comp T) f x := by
  change replace T (Profile.ray ((Arm.represent f).comp R)) x = _
  rw [replace_ray hT,replace,FormalMultilinearSeries.comp_assoc]

theorem replace_mul (hR : R 0 = 0) (hf : Arm.Graded f) (hg : Arm.Graded g) (x : X) :
    replace R (fun z => f z * g z) x = replace R f x * replace R g x := by
  simp only [replace_path,Profile.path_mul (line_zero hR x) hf hg]

theorem replace_sum {α : Type} {s : Finset α} {f : α → X → Direction}
    (hR : R 0 = 0) (hf : ∀ i ∈ s, Arm.Graded (f i)) (x : X) :
    replace R (fun z => ∑ i ∈ s, f i z) x = ∑ i ∈ s, replace R (f i) x := by
  simp only [replace_path,Profile.path_sum (line_zero hR x) hf]

theorem replace_constant (hR : R 0 = 0) (a : ℝ) (x : X) :
    replace R (fun _ => C a) x = C a := by
  rw [replace_path,Profile.path_constant (line_zero hR x)]

theorem replace_add (hR : R 0 = 0) (hf : Arm.Graded f) (hg : Arm.Graded g) (x : X) :
    replace R (fun z => f z + g z) x = replace R f x + replace R g x := by
  simp only [replace_path,Profile.path_add (line_zero hR x) hf hg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag
end
