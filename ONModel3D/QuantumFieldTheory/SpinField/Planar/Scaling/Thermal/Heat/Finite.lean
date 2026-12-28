module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Ratio.Derivative
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The unnormalized heat budget on a finite XY graph. The temperature
moves on every edge. Ginibre positivity then allows retaining an arbitrary
subset of the edge derivatives before passing to any limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat

open Filter MeasureTheory StatisticalMechanics.PhaseDiagram XY
open Collision.Replica.Ratio (fourier_deriv)

variable {I E : Type}

/-- The covariance of two cosines in terms of the real charge moments. -/
def mark (w : Charge I → ℝ) (p r : Charge I) : ℝ :=
  (w (p*r) + w (p/r))/2 - w p * w r

namespace Graph

variable [Fintype I] [Fintype E] (q : E → Charge I) (A d : E → ℝ) (p : Charge I)

/-- Each edge carries its own nonnegative rate of change. -/
def term (t : ℝ) (e : E) : ℝ :=
  d e * mark (fourier q (decrease A d t)) p (q e)

theorem continuous_fourier : Continuous (fun t => fourier q (decrease A d t) p) :=
  continuous_iff_continuousAt.mpr fun t => (fourier_deriv q A d p t).continuousAt

theorem continuous_term (e : E) : Continuous (fun t => term q A d p t e) := by
  unfold term mark
  exact continuous_const.mul ((((continuous_fourier q A d _).add
    (continuous_fourier q A d _)).div_const _).sub
      ((continuous_fourier q A d _).mul (continuous_fourier q A d _)))

theorem term_nonneg {t : ℝ} (hd : ∀ e, 0 ≤ d e)
    (ha : ∀ e, 0 ≤ decrease A d t e) (e : E) : 0 ≤ term q A d p t e := by
  apply mul_nonneg (hd e)
  rw [mark, sub_nonneg, ← Current.fourier_product, mul_comm]
  exact Current.fourier_product_lower q ha p (q e)

/-- The full derivative includes the centering term from the denominator. -/
theorem derivative (t : ℝ) :
    HasDerivAt (fun s => -fourier q (decrease A d s) p) (∑ e, term q A d p t e) t := by
  simpa only [neg_neg, term, mark, Current.fourier_product] using!
    (fourier_deriv q A d p t).neg

theorem total (h : ℝ) :
    (∫ u in (0 : ℝ)..h, ∑ e, term q A d p u e) =
      fourier q A p - fourier q (decrease A d h) p := by
  have hc : Continuous (fun u => ∑ e, term q A d p u e) :=
    continuous_finsetSum _ fun e _ => continuous_term q A d p e
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => derivative q A d p u) (hc.intervalIntegrable _ _),
    decrease_zero, neg_sub_neg]

/-- Integrated response on a fixed collection of retained edges. -/
theorem retained {J : Type} [Fintype J] (e : J ↪ E) {h : ℝ} (hh : 0 ≤ h)
    (hd : ∀ i, 0 ≤ d i) (ha : ∀ i, h * d i ≤ A i) :
    (∫ u in (0 : ℝ)..h, ∑ j, term q A d p u (e j)) ≤
      fourier q A p - fourier q (decrease A d h) p := by
  rw [← total]
  refine intervalIntegral.integral_mono_on hh
    ((continuous_finsetSum _ fun j _ => continuous_term q A d p (e j)).intervalIntegrable _ _)
    ((continuous_finsetSum _ fun i _ => continuous_term q A d p i).intervalIntegrable _ _) ?_
  intro u hu
  have hA (i : E) : 0 ≤ decrease A d u i :=
    sub_nonneg.mpr ((mul_le_mul_of_nonneg_right hu.2 (hd i)).trans (ha i))
  rw [← Finset.sum_map Finset.univ e (term q A d p u)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
    term_nonneg q A d p hd hA i

end Graph

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat
