module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Strip.Mean
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# An approximate contour identity on a rectangle

Only integrability on lines is required for the selected angular
values. Comparison with a single analytic chart on a narrow rectangle
bounds the circulation there by the pointwise error times its perimeter.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation

open Filter Set Metric
open scoped Topology

namespace Harmonic

open MeasureTheory
open Complex (I)

def coord (x y : ℝ) : ℂ := x + y * I
def row (F : ℂ → ℂ) (b x : ℝ) := F (coord x b)
def column (F : ℂ → ℂ) (x b : ℝ) := F (coord x b)

theorem horizontal (b : ℝ) : Continuous fun x => coord x b := by unfold coord; fun_prop
theorem vertical (x : ℝ) : Continuous (coord x) := by unfold coord; fun_prop

structure Readable (F : ℂ → ℂ) : Prop where
  across : ∀ b x y, IntervalIntegrable (row F b) volume x y
  along : ∀ x a b, IntervalIntegrable (column F x) volume a b

def contour (F : ℂ → ℂ) (x y a b : ℝ) : ℂ :=
  (∫ t in x..y, row F a t) - (∫ t in x..y, row F b t) +
    I * (∫ s in a..b, column F y s) - I * ∫ s in a..b, column F x s

variable {F G : ℂ → ℂ} {x y z a b ε : ℝ}

theorem Readable.mul (hf : Readable F) (hg : Continuous G) : Readable (F * G) :=
  ⟨fun b x y => (hf.across b x y).mul_continuousOn (hg.comp (horizontal b)).continuousOn,
    fun x a b => (hf.along x a b).mul_continuousOn (hg.comp (vertical x)).continuousOn⟩

theorem contour_add (hf : Readable F) (x y z a b : ℝ) :
    contour F x y a b + contour F y z a b = contour F x z a b := by
  rw [contour, contour, contour, ← intervalIntegral.integral_add_adjacent_intervals
    (hf.across a x y) (hf.across a y z), ← intervalIntegral.integral_add_adjacent_intervals
    (hf.across b x y) (hf.across b y z)]
  ring

theorem contour_zero (hg : Differentiable ℂ G) (x y a b : ℝ) : contour G x y a b = 0 :=
  Complex.integral_boundary_rect_eq_zero_of_differentiableOn G ⟨x,a⟩ ⟨y,b⟩
    hg.differentiableOn

private theorem integral_close {f g : ℝ → ℂ} (hf : IntervalIntegrable f volume a b)
    (hg : Continuous g) (he : ∀ t ∈ uIcc a b, ‖f t - g t‖ ≤ ε) :
    ‖(∫ t in a..b, f t) - ∫ t in a..b, g t‖ ≤ ε * |b-a| := by
  rw [← intervalIntegral.integral_sub hf (hg.intervalIntegrable a b)]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun t ht =>
    he t (uIoc_subset_uIcc ht)

private theorem rectangle_bound {u v w z u' v' w' z' : ℂ} {A B : ℝ}
    (hu : ‖u - u'‖ ≤ A) (hv : ‖v - v'‖ ≤ A)
    (hw : ‖w - w'‖ ≤ B) (hz : ‖z - z'‖ ≤ B)
    (he : u' - v' + I*w' - I*z' = 0) :
    ‖u - v + I*w - I*z‖ ≤ 2 * A + 2 * B := by
  have eq : u - v + I*w - I*z = ((u-u')-(v-v')) + I*((w-w')-(z-z')) := by
    linear_combination he
  rw [eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul, two_mul, two_mul]
  exact add_le_add ((norm_sub_le _ _).trans (add_le_add hu hv))
    ((norm_sub_le _ _).trans (add_le_add hw hz))

theorem contour_le (hf : Readable F) (hg : Differentiable ℂ G)
    (he : ∀ t ∈ uIcc x y, ∀ s ∈ uIcc a b, ‖F (coord t s) - G (coord t s)‖ ≤ ε) :
    ‖contour F x y a b‖ ≤ 2 * (ε * |y-x|) + 2 * (ε * |b-a|) := by
  have hh (s) (hs : s ∈ uIcc a b) :
      ‖(∫ t in x..y, row F s t) - ∫ t in x..y, row G s t‖ ≤ ε * |y-x| :=
    integral_close (hf.across s x y) (hg.continuous.comp (horizontal s))
      (fun t ht => he t ht s hs)
  have hv (t) (ht : t ∈ uIcc x y) :
      ‖(∫ s in a..b, column F t s) - ∫ s in a..b, column G t s‖ ≤ ε * |b-a| :=
    integral_close (hf.along t a b) (hg.continuous.comp (vertical t)) (he t ht)
  exact rectangle_bound (hh _ left_mem_uIcc) (hh _ right_mem_uIcc)
    (hv _ right_mem_uIcc) (hv _ left_mem_uIcc) (contour_zero hg x y a b)

end Harmonic

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation
end
