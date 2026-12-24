module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The Poisson kernel of the unit disk as a function of the interior point.
On a circle it grows with the real part, and it decreases once multiplied by
the squared distance of the angle from zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity

/-- The Poisson kernel at the point `w`. -/
def disk (w : ℂ) : ℝ := (2 * (1 - w)⁻¹ - 1).re

theorem normSq_one_sub (w : ℂ) : Complex.normSq (1 - w) = 1 - 2 * w.re + ‖w‖ ^ 2 := by
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
  simp
  ring

theorem one_sub_ne_zero {w : ℂ} (h : ‖w‖ < 1) : 1 - w ≠ 0 := by
  intro h0
  rw [← sub_eq_zero.mp h0,norm_one] at h
  exact lt_irrefl _ h

theorem disk_eq {w : ℂ} (h : ‖w‖ < 1) :
    disk w = (1 - ‖w‖ ^ 2) / (1 - 2 * w.re + ‖w‖ ^ 2) := by
  have hn : Complex.normSq (1 - w) ≠ 0 := (map_ne_zero _).mpr (one_sub_ne_zero h)
  rw [← normSq_one_sub,disk]
  simp only [Complex.sub_re,Complex.one_re,Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,
    zero_mul,sub_zero,Complex.inv_re]
  field_simp
  rw [normSq_one_sub]
  ring

theorem disk_denominator_pos {w : ℂ} (h : ‖w‖ < 1) : 0 < 1 - 2 * w.re + ‖w‖ ^ 2 := by
  rw [← normSq_one_sub]
  exact Complex.normSq_pos.mpr (one_sub_ne_zero h)

theorem disk_nonneg {w : ℂ} (h : ‖w‖ < 1) : 0 ≤ disk w := by
  rw [disk_eq h]
  exact div_nonneg (by nlinarith [norm_nonneg w]) (disk_denominator_pos h).le

variable {r : ℝ} {z z' : ℂ}

theorem norm_real_mul (hr : 0 ≤ r) (hz : ‖z‖ = 1) : ‖(r:ℂ) * z‖ = r := by
  rw [norm_mul,hz,mul_one,Complex.norm_real,Real.norm_of_nonneg hr]

theorem disk_mul (hr : 0 ≤ r) (h1 : r < 1) (hz : ‖z‖ = 1) :
    disk (r * z) = (1 - r ^ 2) / (1 - 2 * (r * z.re) + r ^ 2) := by
  rw [disk_eq (by rwa [norm_real_mul hr hz]),norm_real_mul hr hz,Complex.re_ofReal_mul]

private theorem denominator_pos (hr : 0 ≤ r) (h1 : r < 1) (hz : ‖z‖ = 1) :
    0 < 1 - 2 * (r * z.re) + r ^ 2 := by
  have h := disk_denominator_pos (w := r * z) (by rwa [norm_real_mul hr hz])
  rwa [norm_real_mul hr hz,Complex.re_ofReal_mul] at h

theorem disk_mono (hr : 0 ≤ r) (h1 : r < 1) (hz : ‖z‖ = 1) (hz' : ‖z'‖ = 1)
    (h : z'.re ≤ z.re) : disk (r * z') ≤ disk (r * z) := by
  rw [disk_mul hr h1 hz,disk_mul hr h1 hz']
  exact div_le_div_of_nonneg_left (by nlinarith) (denominator_pos hr h1 hz)
    (by nlinarith [mul_le_mul_of_nonneg_left h hr])

theorem disk_weighted (hr : 0 ≤ r) (h1 : r < 1) (hz : ‖z‖ = 1) (hz' : ‖z'‖ = 1)
    (h : z'.re ≤ z.re) : (1 - z.re) * disk (r * z) ≤ (1 - z'.re) * disk (r * z') := by
  have hp := denominator_pos hr h1 hz
  have hp' := denominator_pos hr h1 hz'
  rw [disk_mul hr h1 hz,disk_mul hr h1 hz',← mul_div_assoc,← mul_div_assoc,
    div_le_div_iff₀ hp hp']
  have hs : 0 ≤ (1 - r ^ 2) * ((z.re - z'.re) * (1 - r) ^ 2) :=
    mul_nonneg (by nlinarith) (mul_nonneg (sub_nonneg.mpr h) (sq_nonneg _))
  nlinarith [hs]

/-- Away from the real axis the resolvent of the interval stays bounded. -/
theorem abs_im_le_norm_one_sub (hr : 0 ≤ r) (hz : ‖z‖ = 1) :
    |z.im| ≤ ‖1 - (r:ℂ) * z‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have hs : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h := Complex.sq_norm z
    rw [hz,Complex.normSq_apply] at h
    linarith
  rw [sq_abs,Complex.sq_norm,normSq_one_sub,norm_real_mul hr hz,Complex.re_ofReal_mul]
  nlinarith [sq_nonneg (r - z.re)]

theorem tsum_pow_eq {w : ℂ} (h : ‖w‖ < 1) : ∑' j : ℕ, w ^ j = (1 - w)⁻¹ :=
  tsum_geometric_of_norm_lt_one h

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity
end
