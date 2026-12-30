module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Word
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! One coordinate line for the compact primitive of a solenoidal field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Stream

open Critical Filter MeasureTheory QFTInfra.Foundation
open Motion (Velocity Solenoidal)
open Selection.Observation.Estimate.Discrete.Common.Stokes (Potential velocity velocity_apply)
open Selection.Network.Eliminate.Origin.Cap.Traction (current current_solenoidal)
open scoped Topology ContDiff

variable {i j : Fin 3} {R s t : ℝ} {x : Point 2} {f : Point 2 → ℝ}

def line (i : Fin 3) (x : Point 2) (s : ℝ) : Point 2 :=
  x + (s - x i) • Rotation.axis i

@[simp] theorem line_at (i : Fin 3) (x : Point 2) : line i x (x i) = x := by
  simp [line]

@[simp] theorem line_self (i : Fin 3) (x : Point 2) (s : ℝ) : line i x s i = s := by
  simp [line,Rotation.axis]

theorem line_other (h : j ≠ i) (x : Point 2) (s : ℝ) : line i x s j = x j := by
  simp [line,Rotation.axis,h]

@[simp] theorem line_line (i : Fin 3) (x : Point 2) (s t : ℝ) :
    line i (line i x s) t = line i x t := by
  funext j
  by_cases h : j = i
  · subst j
    simp
  simp only [line_other h]

theorem line_commute (h : i ≠ j) (x : Point 2) (s t : ℝ) :
    line j (line i x s) t = line i (line j x t) s := by
  funext k
  by_cases hi : k = i
  · subst k
    simp only [line_other h,line_self]
  by_cases hj : k = j
  · subst k
    simp only [line_other h.symm,line_self]
  simp only [line_other hi,line_other hj]

theorem line_smooth (i : Fin 3) : ContDiff ℝ ∞ (Function.uncurry (line i)) := by
  unfold Function.uncurry line
  fun_prop

theorem line_deriv (i : Fin 3) (x : Point 2) (s : ℝ) :
    HasDerivAt (line i x) (Rotation.axis i) s := by
  simpa only [one_smul] using!
    (((hasDerivAt_id' s).sub_const (x i)).smul_const (Rotation.axis i)).const_add x

theorem along (hf : ContDiff ℝ ∞ f) (i : Fin 3) (x : Point 2) (s : ℝ) :
    HasDerivAt (fun t => f (line i x t)) (fderiv ℝ f (line i x s) (Rotation.axis i)) s :=
  ((hf.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt s (line_deriv i x s)

theorem slope (hf : ContDiff ℝ ∞ f) (i : Fin 3) (x : Point 2) :
    deriv (fun t => f (line i x t)) (x i) = fderiv ℝ f x (Rotation.axis i) := by
  rw [(along hf i x _).deriv,line_at]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Stream
end
