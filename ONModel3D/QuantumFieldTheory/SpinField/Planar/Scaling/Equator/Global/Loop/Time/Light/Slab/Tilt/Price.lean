module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Tilt.Cube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Flat.Critical
import ONModel3D.StatisticalMechanics.Cylinder.Shape.Width
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Critical pressure normalization uniform in the tilted time length -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Tilt

open StatisticalMechanics Cylinder Filter
open scoped ComplexOrder Topology Matrix.Norms.L2Operator Matrix


variable {δ C : ℝ}

private theorem budget {r k l b P : ℝ} (hr : 0 < r) (hk : 0 ≤ k)
    (hb : 0 ≤ b) (hδ : 0 < δ) (hC : 0 < C)
    (hl' : l ≤ C*r) (hb' : b ≤ C*r) :
    (k*l*b) * (2 * (r * (r*r*P) + δ/(2*C^2)*r)) ≤
      r^3 * (k * (2 * (l*b*P) + δ)) := by
  have he : l*b ≤ C*r * (C*r) := mul_le_mul hl' hb' hb (mul_nonneg hC.le hr.le)
  have hp := mul_le_mul_of_nonneg_left he
    (show 0 ≤ (k*δ*r)/C^2 by positivity)
  calc
    _ = r^3 * (k * (2 * (l*b*P))) + (k*δ*r)/C^2 * (l*b) := by ring
    _ ≤ _ + (k*δ*r)/C^2 * (C*r * (C*r)) := add_le_add le_rfl hp
    _ = _ := by field_simp

/-- A common normalization for all positive diagonal times beyond the
reference width. Only the two cross-sectional periods have upper bounds. -/
theorem critical_upper (hδ : 0 < δ) (hC : 0 < C) :
    ∀ᶠ R in Shape.widths, ∀ᶠ n in atTop, ∀ k l b : ℕ+,
      R ≤ k → R ≤ l → R ≤ b → l.val ≤ C*R.val → b.val ≤ C*R.val → Even b.val →
      Z n k l b ≤ Real.exp (k.val * (2 * Flat.area l b + δ)) := by
  have hh := Flat.critical_bounds (show 0 < δ/(2*C^2) by positivity) zero_lt_one
  filter_upwards [hh,Shape.even] with R hR he
  have hp : (R.val:ℝ) ≤ 1 * R.val := by rw [one_mul]
  filter_upwards [hR R R R le_rfl le_rfl le_rfl hp hp hp] with n hn k l b hk hl hb hl' hb' heb
  have h₀ := Skew.Z_nonneg (w n) (edge n) k.val l.val b.val
  have hr : 0 < R.val := R.pos
  apply (pow_le_pow_iff_left₀ h₀ (Real.exp_pos _).le (pow_pos hr 3).ne').mp
  refine (cube n k l b R hk hl hb he heb).trans ?_
  rw [← Real.exp_log (Flat.Z_pos n R R R), ← Real.exp_natCast_mul,
    ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, Real.exp_le_exp]
  push_cast
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hn.2.2 zero_le_two) (by positivity)) ?_
  exact budget (Nat.cast_pos.mpr hr) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hδ hC hl' hb'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Tilt
end
