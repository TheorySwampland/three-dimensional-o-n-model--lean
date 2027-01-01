module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Support.Fee
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! After allowing the number of parent supports to grow linearly
in the child count divided by the ratio, spend at most one quarter
of the original exponential weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

namespace Price

variable {b p d γ A C D c M : ℝ} {m n : ℕ}

theorem reserve (ha : 0 < A) (hc : 8*(C+2) ≤ A) (hb : 0 < b)
    (hd : 8*((A+2)*M) ≤ A*b) (h : (n:ℝ) ≤ M * (1 + (m:ℝ)/b)) :
    (A+2)*n + (C+2)*m ≤ A*m/4 + (A+2)*M := by
  have ht := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ A+2)
  have hu : (A+2)*M*((m:ℝ)/b) ≤ A*m/8 := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg m)]
  rw [mul_add,mul_one,mul_add,← mul_assoc (A+2) M ((m:ℝ)/b)] at ht
  linarith only [ht,hu,mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg m)]

theorem slack (ha : 0 ≤ A) (h : (A+2)*n + (C+2)*m ≤ A*m/4 + D) :
    A*n + C*m ≤ D + A*m - m := by
  linarith only [h,Nat.cast_nonneg (α := ℝ) m,Nat.cast_nonneg (α := ℝ) n,
    mul_nonneg ha (Nat.cast_nonneg m)]

theorem sufficient (ha : 0 < A) (M : ℝ) :
    ∀ᶠ b : ℕ in atTop, 8*((A+2)*M) ≤ A*b := by
  have ht : Tendsto (fun b : ℕ => A*(b:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop ha
  exact ht.eventually (eventually_ge_atTop _)

end Price

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
