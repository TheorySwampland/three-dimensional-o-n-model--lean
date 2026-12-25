module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle.Input
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle.Smooth.Integral
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle.Smooth.Dirichlet
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial.Excess
import Mathlib.Algebra.Order.Chebyshev

/-! A lattice point is a bounded window up to the Laplacian of a small window,
plateau/border.md. The remainder is the fourth power of a Dirichlet kernel of the Laplacian,
and the small window is its difference quotient, bounded by the Cauchy inequality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle

open MeasureTheory Polynomial
open Duration (Window)
open Infrared (scalarLaplace)
open Walk (Cube grid wave)

namespace Smooth

theorem integrable_resolvent (m : ℝ) :
    Integrable (fun p : Cube => ((1 + m ^ 2 * rate p) ^ 2)⁻¹) grid :=
  (continuous_resolvent m).integrable_of_hasCompactSupport (.of_compactSpace _)

/-- The values of a window from a bound of its polynomial. -/
theorem abs_kernel_le {q : ℝ[X]} {m A J : ℝ} (hA : 0 ≤ A)
    (hq : ∀ t, 0 ≤ t → t ≤ 12 → |q.eval t| ≤ A * ((1 + m ^ 2 * t) ^ 2)⁻¹)
    (hJ : ∫ p, ((1 + m ^ 2 * rate p) ^ 2)⁻¹ ∂grid ≤ J) (x : Site) : |kernel q x| ≤ A * J := by
  rw [kernel_apply, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((integrable_resolvent m).const_mul A)
    (.of_forall fun p => ?_)).trans ?_
  · rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans
      (hq _ (rate_nonneg p) (rate_le p))
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hJ hA

/-- The square sum of a window from a bound of its polynomial. -/
theorem kernel_square_le {g : ℝ[X]} {m A J : ℝ} (hA : 0 ≤ A)
    (hg : ∀ t, 0 ≤ t → t ≤ 12 → g.eval t ^ 2 ≤ A * ((1 + m ^ 2 * t) ^ 2)⁻¹)
    (hJ : ∫ p, ((1 + m ^ 2 * rate p) ^ 2)⁻¹ ∂grid ≤ J) :
    ∑ x ∈ (kernel g).support, kernel g x ^ 2 ≤ A * J := by
  rw [kernel_square]
  have hc : Continuous fun p : Cube => g.eval (rate p) ^ 2 :=
    (g.continuous.comp continuous_rate).pow 2
  refine (integral_mono (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
    ((integrable_resolvent m).const_mul A)
    fun p => hg _ (rate_nonneg p) (rate_le p)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hJ hA

end Smooth

open Smooth in
/-- A point is a bounded window of size `r` up to the Laplacian of a small window. -/
theorem smooth : Smooth := by
  obtain ⟨K, hK, hJ⟩ := integral_resolvent
  refine ⟨10816 * K + 1, by positivity, fun r hr => ?_⟩
  obtain ⟨q, g, hq, hg, he, hb⟩ := exists_pair (r / 4)
  set m : ℝ := 2 * (r / 4 : ℕ) + 1 with hm
  have hm0 : 0 < m := by positivity
  have hr0 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h1 : (r : ℝ) ≤ 4 * m := by
    have : r ≤ 4 * (2 * (r / 4) + 1) := by omega
    rw [hm]
    exact_mod_cast this
  have h2 : m ≤ 2 * r := by
    have : 2 * (r / 4) + 1 ≤ 2 * r := by omega
    rw [hm]
    exact_mod_cast this
  have hs : (Finsupp.single 0 1 - scalarLaplace (kernel g) : Window) = kernel q := by
    rw [← kernel_X_mul, he, ← kernel_one, ← kernel_sub, sub_sub_cancel]
  have hd : (kernel g).support ⊆ box r := kernel_support (hg.trans (by omega))
  refine ⟨kernel g, hd, ?_, ?_, fun x => ?_⟩
  · rw [hs]
    exact kernel_support (hq.trans (by omega))
  · have h3 := kernel_square_le (by positivity) (fun t h0 h1 => (hb t h0 h1).2) (hJ m hm0)
    have h4 : (∑ x ∈ (kernel g).support, |kernel g x|) ^ 2 ≤ 216 * K * r ^ 4 := by
      refine sq_sum_le_card_mul_sum_sq.trans ?_
      simp only [sq_abs]
      have h5 : ((kernel g).support.card : ℝ) ≤ (3 * r) ^ 3 := by
        refine (Nat.cast_le.mpr (Finset.card_le_card hd)).trans ?_
        rw [Radial.card_box]
        exact pow_le_pow_left₀ (by positivity) (by linarith) 3
      have h6 : 4 * m ^ 4 * (K / m ^ 3) ≤ 8 * r * K := by
        rw [show 4 * m ^ 4 * (K / m ^ 3) = 4 * K * m by field_simp]
        nlinarith [mul_le_mul_of_nonneg_left h2 hK]
      refine (mul_le_mul h5 (h3.trans h6) (Finset.sum_nonneg fun x _ => sq_nonneg _)
        (by positivity)).trans_eq (by ring)
    refine le_of_sq_le_sq (h4.trans ?_) (by positivity)
    rw [mul_pow, ← pow_mul]
    exact mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hK hK]) (by positivity)
  · rw [hs]
    refine (abs_kernel_le (by norm_num) (fun t h0 h1 => (hb t h0 h1).1) (hJ m hm0) x).trans ?_
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 := pow_le_pow_left₀ (by positivity) h1 3
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 169 * K by positivity)
    have h5 : 0 ≤ m ^ 3 := by positivity
    linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle
end
