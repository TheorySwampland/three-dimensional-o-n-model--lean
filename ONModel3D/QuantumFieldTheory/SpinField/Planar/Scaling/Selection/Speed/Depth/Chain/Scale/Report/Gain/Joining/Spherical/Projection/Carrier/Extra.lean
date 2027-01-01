module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Carrier.Fee
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The extra factor paid on each first-round packet covers the
second-round graph normalization and leaves a factor of two for
complex multilinear extension in every slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

namespace Carrier

variable {E G U V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {C : ℝ}

def extra (b p D : ℝ) := b^p*D*4

variable {b p D k : ℝ} {m n : ℕ}

theorem extra_pos (hb : 1 ≤ b) (p : ℝ) (hd : 1 ≤ D) : 0 < extra b p D := by
  have hb' := zero_lt_one.trans_le hb
  have hd' := zero_lt_one.trans_le hd
  unfold extra
  positivity

theorem cover (hb : 1 ≤ b) (hp : 0 ≤ p) (hd : 1 ≤ D) (hn : 0 < n) :
    b^p*D*2^n ≤ (extra b p D)^n * (1/2)^n := by
  have hx : 1 ≤ b^p*D := one_le_mul_of_one_le_of_one_le (one_le_rpow hb hp) hd
  have he : b^p*D ≤ (b^p*D)^n := by
    simpa only [pow_one] using pow_le_pow_right₀ hx (show 1 ≤ n from hn)
  unfold extra
  rw [← mul_pow,mul_assoc _ (4:ℝ),show (4:ℝ)*(1/2) = 2 by norm_num,mul_pow]
  exact mul_le_mul_of_nonneg_right he (by positivity)

theorem extra_bound (hb : 1 ≤ b) (hp : 0 ≤ p) (hd : 1 ≤ D) (hn : 0 < n)
    (ha : 4*k*m ≤ C) :
    (extra b p D)⁻¹^n * Price.weight b p (4*k) m * (D*2^n) ≤ (1/2)^n * exp C := by
  have h₀ := zero_lt_one.trans_le hd
  have he := extra_pos hb p hd
  rw [inv_pow,mul_assoc,inv_mul_le_iff₀ (pow_pos he n)]
  unfold Price.weight
  have ht : 0 ≤ Price.extra b p m := by
    have h₁ := zero_lt_one.trans_le hb
    unfold Price.extra
    split <;> positivity
  refine le_trans (b := exp C * (b^p*D*2^n)) ?_ ?_
  · rw [← mul_assoc (exp C) (b^p*D),← mul_assoc (exp C) (b^p),← mul_assoc _ D]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul (exp_le_exp.mpr ha) (Price.upper hb hp m) ht (exp_pos _).le) h₀.le)
      (by positivity)
  rw [← mul_assoc _ _ (exp C),mul_comm _ (exp C)]
  exact mul_le_mul_of_nonneg_left (cover hb hp hd hn) (exp_pos _).le

end Carrier


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
