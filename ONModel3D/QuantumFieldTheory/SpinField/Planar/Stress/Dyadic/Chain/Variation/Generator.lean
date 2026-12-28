module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Variation.Profile

/-! # The two velocity derivatives of a moving window -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open QFTInfra.Foundation Matrix

open MeasureTheory
namespace Variation

open Critical StatisticalMechanics StatisticalMechanics.PhaseDiagram
open scoped ContDiff

/-- A test line suffices for the infinitesimal generator in pullback
coordinates. -/
def line (k : ℝ) (x : Point 2) (X : Motion) (y : Point 2) (t : ℝ) : Point 2 :=
  y + t • speed k x X y

theorem line_zero (k : ℝ) (x : Point 2) (X : Motion) (y : Point 2) :
    line k x X y 0 = y := by simp [line]

theorem line_derivative (k : ℝ) (x : Point 2) (X : Motion) (y : Point 2) (t : ℝ) :
    HasDerivAt (line k x X y) (speed k x X y) t := by
  have hd := ((hasDerivAt_id' t).smul_const (speed k x X y)).const_add y
  rw [one_smul] at hd
  exact hd

theorem speed_derivative (k : ℝ) (x : Point 2) (X Y : Motion)
    (y : Point 2) (t : ℝ) :
    HasDerivAt (fun r => speed k x Y (line k x X y r)) (-(speed k x X y ⨯₃ Y.2)) t := by
  have he (r : ℝ) : speed k x Y (line k x X y r) = speed k x Y y +
      r • (-(speed k x X y ⨯₃ Y.2)) := by
    rw [speed_eq, line, map_add crossProduct, LinearMap.add_apply,
      map_smul crossProduct, LinearMap.smul_apply, smul_neg, speed_eq k x Y y]
    abel
  simp only [he]
  simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (-(speed k x X y ⨯₃ Y.2))).const_add
    (speed k x Y y)

theorem line_profile_derivative (W : Grid.Window) (k : ℝ) (g : SpinGroup 3)
    (x : Point 2) (X : Motion) (y : Point 2) :
    HasDerivAt (fun t => W.profile k none g (line k x X y t)) (generator W k g x X y) 0 := by
  have hd := (orient g⁻¹).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (line_derivative k x X y 0)
  have hf := (W.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hd
  simp only [Function.comp_apply, line_zero] at hf
  exact hf

theorem generator_derivative (W : Grid.Window) (k : ℝ) (g : SpinGroup 3)
    (x : Point 2) (X Y : Motion) (y : Point 2) :
    HasDerivAt (fun t => generator W k g x Y (line k x X y t))
      (orderedProfile W k g x X Y y) 0 := by
  have hd := (orient g⁻¹).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (line_derivative k x X y 0)
  have he := (orient g⁻¹).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (speed_derivative k x X Y y 0)
  have hf := ((W.smooth.fderiv_right (m := ∞) (by simp)).differentiable
    (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hd
  have hr := hf.clm_apply he
  simp only [Function.comp_apply, line_zero] at hr
  exact hr

end Variation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
