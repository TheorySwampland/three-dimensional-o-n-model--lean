module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Angle.Circle
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! First and second angular derivatives. A map only needs to be
regular in a neighborhood of each point on the unit sphere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Angle

open QFTInfra.Foundation QFTInfra.CFT Stress.Geometry
open Real Filter Matrix
open scoped Topology RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Point 2 → E} {x y : Point 2}

/-- Smoothness at each unit direction. -/
def Regular (F : Point 2 → E) : Prop :=
  ∀ x : Point 2, radius x = 1 → ContDiffAt ℝ ∞ F x

def first (F : Point 2 → E) (x y : Point 2) : E := deriv (F ∘ arc x y) 0

def second (F : Point 2 → E) (x y : Point 2) : E := deriv (deriv (F ∘ arc x y)) 0

theorem Regular.smooth (hf : Regular F) (ho : Ortho x y) :
    ContDiff ℝ ∞ (F ∘ arc x y) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  exact (hf _ (ho.rotated t).left).comp t (arc_smooth _ _).contDiffAt

theorem Regular.smooth_deriv (hf : Regular F) (ho : Ortho x y) :
    ContDiff ℝ ∞ (deriv (F ∘ arc x y)) :=
  (contDiff_infty_iff_deriv.mp (hf.smooth ho)).2

theorem Regular.has_first (hf : Regular F) (ho : Ortho x y) :
    HasDerivAt (F ∘ arc x y) (first F x y) 0 :=
  (hf.smooth ho).differentiable (by simp) 0 |>.hasDerivAt

theorem Regular.has_second (hf : Regular F) (ho : Ortho x y) :
    HasDerivAt (deriv (F ∘ arc x y)) (second F x y) 0 :=
  (hf.smooth_deriv ho).differentiable (by simp) 0 |>.hasDerivAt

theorem Regular.along (hf : Regular F) (ho : Ortho x y) (t : ℝ) :
    deriv (F ∘ arc x y) t = fderiv ℝ F (arc x y t) (speed x y t) :=
  (((hf _ (ho.rotated t).left).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    (arc_deriv x y t)).deriv

theorem Regular.first_eq (hf : Regular F) (ho : Ortho x y) :
    first F x y = fderiv ℝ F x y := by
  rw [first, hf.along ho, arc_zero, speed_zero]

def hess (F : Point 2 → E) (x : Point 2) :=
  fderiv ℝ (fderiv ℝ F) x

theorem Regular.gradient (hf : Regular F) : Regular (fderiv ℝ F) :=
  fun x hx => (hf x hx).fderiv_right (by simp)

theorem Regular.hess_symm (hf : Regular F) (hx : radius x = 1) (a b : Point 2) :
    hess F x a b = hess F x b a :=
  (hf x hx).isSymmSndFDerivAt (by simp) a b

theorem Regular.has_gradient (hf : Regular F) (ho : Ortho x y) :
    HasDerivAt (fderiv ℝ F ∘ arc x y) (hess F x y) 0 := by
  have h := hf.gradient.has_first ho
  rw [hf.gradient.first_eq ho] at h
  exact h

theorem Regular.second_eq (hf : Regular F) (ho : Ortho x y) :
    second F x y = hess F x y y - fderiv ℝ F x x := by
  have h := ((hf.has_gradient ho).clm_apply (speed_deriv x y 0)).deriv
  rw [speed_zero, arc_zero, Function.comp_apply, arc_zero, map_neg, ← sub_eq_add_neg] at h
  rw [second, funext (hf.along ho)]
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Angle
end
