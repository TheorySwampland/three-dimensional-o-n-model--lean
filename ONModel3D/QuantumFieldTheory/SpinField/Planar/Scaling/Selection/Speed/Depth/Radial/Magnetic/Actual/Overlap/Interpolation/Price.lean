module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Interpolation.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Interpolation.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lattice.Estimate.Capacity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Contract all sample directions at once. The gap above sixteen times
the requested degree pays for the fixed interpolation matrix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Interpolation

open Filter Finset Meet
open Ancestor.Shift.Scale (Rapid constant)
open scoped Classical

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {k n d i : ℕ} {l : Filter ℕ} {a y : ℕ → ℝ}

def unit (k : ℕ) : ℝ := ((k^2:ℕ)+1:ℝ)⁻¹

theorem unit_pos (k : ℕ) : 0 < unit k := by unfold unit; positivity

theorem node {x : X} (hx : ‖x‖ ≤ 1) (hi : i ≤ k^2) :
    ‖(unit k*i) • x‖ ≤ 1 := by
  have hu := unit_pos k
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ unit k*i)]
  refine (mul_le_of_le_one_right (by positivity) hx).trans ?_
  rw [unit,inv_mul_le_iff₀ (by positivity),mul_one]
  exact (Nat.cast_le.mpr hi).trans (le_add_of_nonneg_right zero_le_one)

theorem payment (ha : PositiveScale l a) (hy : PositiveScale l y) (hp : Rapid l a y)
    (hd : 16*d < n) (k M : ℕ) :
    ∀ᶠ s in l, price k d * y s^n ≤ (y s^16*unit k)^d * a s^M := by
  have hu := unit_pos k
  let D := price k d / (unit k)^d
  have h := (constant ha (abs_nonneg D)).times hp
  have hf : 0 ≤ price k d := by unfold price; exact sum_nonneg fun _ _ => abs_nonneg _
  filter_upwards [h M (Nat.cast_nonneg _),ha.pos,hy.pos,hy.zero.eventually_le_const one_pos]
    with s he ha' hy' ht
  have hb := (mul_le_mul_of_nonneg_right (le_abs_self D) hy'.le).trans
    (he.2.trans (Lattice.accuracy ha' M))
  unfold D at hb
  rw [div_mul_eq_mul_div,div_le_iff₀ (pow_pos hu d)] at hb
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hy'.le ht (show 16*d+1 ≤ n from hd)) hf).trans ?_
  rw [pow_succ,mul_pow,← pow_mul]
  exact (by ring : price k d * (y s^(16*d)*y s) = y s^(16*d)*(price k d*y s)).le.trans
    ((mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Interpolation
end
