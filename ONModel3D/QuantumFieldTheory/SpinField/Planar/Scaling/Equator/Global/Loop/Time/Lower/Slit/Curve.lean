module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! A Lipschitz slit joining the two extreme points of a disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Slit

open Set Filter MeasureTheory
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Opening.Guard (spot Flat)
open Stress.Fixed.Construction.Displacement.Report (Layer.cmi)

/-- The horizontal offset at unit scale. The graph is parametrized by height. -/
structure Curve where
  offset : ℝ → ℝ
  top : offset 1 = 0
  bottom : offset (-1) = 0
  bound : ∀ y, |offset y| ≤ 1/4
  lip : ∀ x y, |offset x - offset y| ≤ |x-y|/4

def Curve.line (f : Curve) (r y : ℝ) := r * f.offset (y / r)

def Column (f : Curve) (w r : ℝ) : Set ℂ :=
  {z | |z.re - f.line r z.im| ≤ w*r ∧ |z.im| ≤ 2*r}

variable (f : Curve) {r w w' : ℝ} {z : ℂ}

theorem Curve.line_lip (hr : 0 < r) (x y : ℝ) :
    |f.line r x - f.line r y| ≤ |x-y|/4 := by
  rw [line,line,← mul_sub,abs_mul,abs_of_pos hr]
  refine (mul_le_mul_of_nonneg_left (f.lip _ _) hr.le).trans_eq ?_
  rw [← sub_div,abs_div,abs_of_pos hr]
  field_simp

theorem Curve.line_bound (hr : 0 ≤ r) (y : ℝ) : |f.line r y| ≤ r/4 := by
  rw [line,abs_mul,abs_of_nonneg hr]
  simpa only [mul_one_div] using mul_le_mul_of_nonneg_left (f.bound (y/r)) hr

theorem column_norm (hr : 0 ≤ r) (hw : w ≤ 1/2) (hz : z ∈ Column f w r) :
    ‖z‖ ≤ 3*r := by
  have h₀ := (abs_sub_abs_le_abs_sub z.re _).trans hz.1
  exact (Complex.norm_le_abs_re_add_abs_im z).trans (by
    linarith only [hr,h₀,hz.2,mul_le_mul_of_nonneg_right hw hr,f.line_bound hr z.im])

theorem column_mono (hr : 0 ≤ r) (hw : w ≤ w') : Column f w r ⊆ Column f w' r :=
  fun _ hz => ⟨hz.1.trans (mul_le_mul_of_nonneg_right hw hr),hz.2⟩

end Slit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
