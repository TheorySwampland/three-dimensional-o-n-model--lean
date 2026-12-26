module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Energy.Lattice
import Mathlib.Tactic

/-! The nonconstant modes have a uniformly bounded logarithmic contribution at every positive integer aspect ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open Filter Real
open scoped Topology

variable {N L : ℕ+} {β ρ p c : ℝ} {r : ℕ}

theorem omega_pos (k : Mode) : 0 < omega k :=
  mul_pos (by positivity) (zero_lt_one.trans_le (Energy.length_ge k))

theorem exp_le (hr : 0 < r) (k : Mode) :
    Real.exp (-(r : ℝ) * omega k) ≤ Real.exp (-(omega k)) := by
  rw [Real.exp_le_exp, neg_mul]
  exact neg_le_neg (le_mul_of_one_le_left (omega_pos k).le (by exact_mod_cast hr))

theorem mode_pos (hr : 0 < r) (k : Mode) :
    0 < 1 - Real.exp (-(r : ℝ) * omega k) :=
  sub_pos.mpr ((exp_le hr k).trans_lt
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (omega_pos k))))

theorem log_bound {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1) :
    ‖Real.log (1 - x)‖ ≤ (1 - y)⁻¹ * x := by
  have hp := sub_pos.mpr (hxy.trans_lt hy)
  rw [Real.norm_eq_abs, abs_of_nonpos (Real.log_nonpos hp.le (sub_le_self _ hx)),
    ← Real.log_inv]
  refine (Real.log_le_sub_one_of_pos (inv_pos.mpr hp)).trans ?_
  rw [inv_mul_eq_div]
  exact le_trans (show (1 - x)⁻¹ - 1 = x / (1 - x) by field_simp; ring).le
    (div_le_div_of_nonneg_left hx (sub_pos.mpr hy) (sub_le_sub_left hxy _))

theorem summable_log (hr : 0 < r) :
    Summable (fun k : Mode => Real.log (1 - Real.exp (-(r : ℝ) * omega k))) := by
  have hs := Energy.summable_modes (by positivity : 0 < 2 * π)
  have hy : Real.exp (-(2 * π)) < 1 := Real.exp_lt_one_iff.mpr (by have := pi_pos; linarith)
  refine Summable.of_norm_bounded (hs.mul_left (1 - Real.exp (-(2 * π)))⁻¹) fun k => ?_
  have h : Real.exp (-(omega k)) ≤ Real.exp (-(2 * π)) :=
    Real.exp_le_exp.mpr (neg_le_neg
      (le_mul_of_one_le_right (by positivity) (Energy.length_ge k)))
  exact (log_bound (Real.exp_pos _).le ((exp_le hr k).trans h) hy).trans
    (mul_le_mul_of_nonneg_left (exp_le hr k) (inv_nonneg.mpr (sub_nonneg.mpr hy.le)))

theorem B_nonneg (hr : 0 < r) : 0 ≤ B r :=
  mul_nonneg_of_nonpos_of_nonpos (by norm_num) (tsum_nonpos fun k =>
    Real.log_nonpos (mode_pos hr k).le (sub_le_self _ (Real.exp_pos _).le))

theorem B_le (hr : 0 < r) : B r ≤ B 1 := by
  unfold B
  refine mul_le_mul_of_nonpos_left ((summable_log Nat.one_pos).tsum_le_tsum
    (fun k => Real.log_le_log (mode_pos Nat.one_pos k) ?_) (summable_log hr)) (by norm_num)
  simpa only [Nat.cast_one, neg_one_mul] using
    sub_le_sub_left (exp_le hr k) 1

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
