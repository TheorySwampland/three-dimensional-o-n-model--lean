module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Fan.Circle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two comparison points on the unit circle at a prescribed
chordal distance from the central direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Patch

open Set Metric Real
open scoped ComplexConjugate
variable {e z y a b : ℂ} {s R p q u w r d t σ : ℝ}

def height (r : ℝ) := √(r^2 - r^4/4)

def point (e : ℂ) (r σ : ℝ) :=
  (((1-r^2/2:ℝ) : ℂ) + ((σ*height r:ℝ) : ℂ)*Complex.I) * e

theorem coordinates (he : ‖e‖ = 1) (r σ : ℝ) :
    (point e r σ * conj e).re = 1-r^2/2 ∧ (point e r σ * conj e).im = σ*height r := by
  rw [point,mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,he]
  simp only [one_pow,Complex.ofReal_one,mul_one,Complex.add_re,Complex.add_im,
    Complex.mul_I_re,Complex.mul_I_im,Complex.ofReal_re,Complex.ofReal_im,neg_zero,add_zero,zero_add,
    and_self]

theorem norm (he : ‖e‖ = 1) (z : ℂ) : ‖z * conj e‖ = ‖z‖ := by
  rw [norm_mul,RCLike.norm_conj,he,mul_one]

theorem distance (he : ‖e‖ = 1) (z y : ℂ) : dist (z * conj e) (y * conj e) = dist z y := by
  rw [dist_eq_norm,← sub_mul,norm he,dist_eq_norm]

theorem square (he : ‖e‖ = 1) (z : ℂ) :
    dist z e ^ 2 = ‖z‖^2 + 1 - 2*(z * conj e).re := by
  rw [← distance he,← norm he z,Complex.mul_conj,Complex.normSq_eq_norm_sq,he]
  simp only [one_pow,Complex.ofReal_one,dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,
    Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
  ring

theorem square_height (hr : r ∈ Ioc (0:ℝ) 1) : height r ^ 2 = r^2 - r^4/4 := by
  have hv := pow_le_pow_of_le_one hr.1.le hr.2 (show 2 ≤ (4:ℕ) by decide)
  exact sq_sqrt (by linarith only [hv,sq_nonneg r])

theorem high (hr : r ∈ Ioc (0:ℝ) 1) : r/2 ≤ height r := by
  have hv := pow_le_pow_of_le_one hr.1.le hr.2 (show 2 ≤ (4:ℕ) by decide)
  exact Real.le_sqrt_of_sq_le (by linarith only [hv,sq_nonneg r])

theorem unit (he : ‖e‖ = 1) (hr : r ∈ Ioc (0:ℝ) 1) (hσ : |σ| = 1) :
    ‖point e r σ‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,← norm he,Complex.sq_norm,
    Complex.normSq_apply,(coordinates he r σ).1,(coordinates he r σ).2,
    ← sq,← sq,mul_pow,← sq_abs σ,hσ,square_height hr]
  ring

theorem on_ring (he : ‖e‖ = 1) (hr : r ∈ Ioc (0:ℝ) 1) (hσ : |σ| = 1) :
    dist (point e r σ) e = r := by
  rw [← sq_eq_sq₀ dist_nonneg hr.1.le,square he,unit he hr hσ,(coordinates he r σ).1]
  ring

theorem separated (he : ‖e‖ = 1) (hr : r ∈ Ioc (0:ℝ) 1) :
    r ≤ dist (point e r 1) (point e r (-1)) := by
  rw [← distance he,dist_eq_norm]
  refine le_trans ?_ (Complex.abs_im_le_norm _)
  rw [Complex.sub_im,(coordinates he r 1).2,(coordinates he r (-1)).2]
  exact (by linarith only [high hr] : r ≤ 1 * height r - -1 * height r).trans (le_abs_self _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Patch
end
