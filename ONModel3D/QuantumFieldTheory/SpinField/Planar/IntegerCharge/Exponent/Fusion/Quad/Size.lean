module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad.Distance
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad.Grid
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample.Width
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Fix the dyadic gap from the continuum separation before passing
to finer meshes. The constant in the ratio estimate is independent of
this gap, even though the starting mesh may depend on it. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad

open Scaling Scaling.Collision Filter QFTInfra.Foundation

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ α : ℝ}

theorem size (h : Data ν S z μ Δ α) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x y : Point 2}, x ≠ y → d x y ≤ 1 / 1024 →
      ∃ m : ℕ, Size ν α C m x y := by
  obtain ⟨_,C,_,hC,hr⟩ := Sample.ratios h.free h.pos h.fixed (D := 1) le_rfl
  refine ⟨C * (32 : ℝ) ^ α,by positivity,fun {x y} hxy hd => ?_⟩
  have hp := d_pos hxy
  let u : Critical.Spacing := ⟨32 * d x y,mul_pos (by norm_num) hp⟩
  have hu : u.val ≤ 1 / (2 : ℝ) ^ 5 := by
    change 32 * d x y ≤ _
    linarith only [hd]
  obtain ⟨m,hm,hw⟩ := Sample.choose_width le_rfl 5 hu
  have hg : (2 : ℝ) ^ m * (32 * d x y) ≤ 2 := by
    simpa only [u,mul_one] using hw.2
  refine ⟨m,hm,?_⟩
  filter_upwards [width hg,hr m u hw] with j hj hj'
  refine ⟨hj,hj'.2.trans_eq ?_⟩
  change C * (32 * d x y) ^ α = _
  rw [Real.mul_rpow (by norm_num) hp.le,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad
