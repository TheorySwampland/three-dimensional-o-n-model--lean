module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact.Shell
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Positive.Exterior.Zone
import Mathlib.Tactic.Linarith

/-! The shell patch at negative unit time stays strictly behind the
reflection plane, even after adding the Gibbs boundary layer. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact

open Critical Filter QFTInfra.Foundation StatisticalMechanics PhaseDiagram
open NonGaussian.Harmonic.Pair (axisPoint)
open scoped Topology

theorem negative_patch {a : ℕ → Spacing} (ha : Vanishing a) :
    ∀ᶠ k in atTop, ∀ x ∈ neighborhood (patch (a k) 1 (axisPoint (-1))), x 0 < 0 := by
  filter_upwards [Tendsto.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 8) ha] with k hk x hx
  let b := a k
  let d := innerRadius b 1
  let c := Collision.cell b ((1 : ℝ) • axisPoint (-1))
  have hd : b.val * d ≤ 1 / 8 := by
    have hb : 0 < 8 * b.val := mul_pos (by norm_num) b.property
    have hf : (d : ℝ) ≤ 1 / (8 * b.val) := Nat.floor_le (div_nonneg zero_le_one hb.le)
    nlinarith only [(le_div_iff₀ hb).mp hf]
  have hc : b.val * (c 0 : ℝ) ≤ -1 := by
    have hf : (c 0 : ℝ) ≤ (-1 : ℝ) / b.val := by
      simpa only [c, Collision.cell, one_smul, axisPoint, Pi.single_eq_same] using
        Int.floor_le ((-1 : ℝ) / b.val)
    simpa only [mul_comm b.val] using (le_div_iff₀ b.property).mp hf
  have hbox : x - c ∈ box (d + 1) := (mem_move c (x - c)).mp (by
    rw [add_comm c, sub_add_cancel]
    exact Stress.Fixed.Gap.Screen.Positive.Exterior.moved_neighborhood c d hx)
  have hdx : x 0 - c 0 ≤ (d : ℤ) + 1 := by
    simpa only [Pi.sub_apply, Nat.cast_add, Nat.cast_one] using
      ((Pressure.box_mem_iff _ _).mp hbox 0).2
  have hr : (x 0 : ℝ) - (c 0 : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast hdx
  have hk' : b.val ≤ 1 / 8 := hk
  have hneg : b.val * (x 0 : ℝ) < 0 := by
    nlinarith only [mul_le_mul_of_nonneg_left hr b.property.le, hk', hd, hc]
  exact_mod_cast neg_of_mul_neg_right hneg b.property.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact
