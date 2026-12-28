module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth.Series
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Integration of the bond series, including the full signed
expansion. The scalar exponential of the sum of absolute edge
readings dominates both choices of the forced-bond weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth

open MeasureTheory Finset Filter Real
open scoped Topology

namespace Coin

variable {S Z : Type} [Fintype S] [TopologicalSpace Z] [CompactSpace Z]
  [MeasurableSpace Z] [OpensMeasurableSpace Z]
  {x : Z → S → ℝ} {F : Z → ℝ} {μ : Measure Z} [IsFiniteMeasure μ]

private theorem integrate (hx : ∀ s, Continuous (fun z => x z s)) (hf : Continuous F)
    (r : ∀ n, (Fin n → S) → Z → ℝ) (hr : ∀ n f, Continuous (r n f))
    (hu : ∀ n f z, ‖r n f z‖ ≤ 1) {G : Z → ℝ}
    (h : ∀ z, HasSum (fun n : ℕ =>
      (∑ f : Fin n → S, r n f z * ∏ i, x z (f i)) / n.factorial) (G z)) :
    HasSum (fun n : ℕ => (∑ f : Fin n → S, ∫ z, F z *
      (r n f z * ∏ i, x z (f i)) ∂μ) / n.factorial) (∫ z, F z * G z ∂μ) := by
  let P (n : ℕ) z := ∑ f : Fin n → S, r n f z * ∏ i, x z (f i)
  let X z := ∑ s, ‖x z s‖
  have hX : Continuous X := continuous_finsetSum _ fun s _ => (hx s).norm
  have hp (n : ℕ) (f : Fin n → S) :
      Continuous fun z => r n f z * ∏ i, x z (f i) :=
    (hr n f).mul (continuous_finsetProd _ fun i _ => hx (f i))
  have ht (n : ℕ) : Continuous (P n) := continuous_finsetSum _ fun f _ => hp n f
  have hb (n : ℕ) (z : Z) : ‖P n z‖ ≤ X z ^ n := by
    rw [show X z ^ n = ∑ f : Fin n → S, ∏ i, ‖x z (f i)‖ from power _ _]
    refine (norm_sum_le _ _).trans (sum_le_sum fun f _ => ?_)
    rw [norm_mul, norm_prod]
    exact mul_le_of_le_one_left (prod_nonneg fun _ _ => norm_nonneg _) (hu _ _ _)
  let B (n : ℕ) z := ‖F z‖ * (X z ^ n / n.factorial)
  have he (z : Z) : HasSum (fun n => B n z) (‖F z‖ * exp (X z)) :=
    (Critical.exp_series _).mul_left _
  have hs : HasSum (fun n : ℕ => ∫ z, F z * (P n z / n.factorial) ∂μ)
      (∫ z, F z * G z ∂μ) := by
    refine hasSum_integral_of_dominated_convergence B
      (fun n => (hf.mul ((ht n).div_const _)).aestronglyMeasurable)
      (fun n => .of_forall fun z => ?_) (.of_forall fun z => (he z).summable)
      ?_ (.of_forall fun z => (h z).mul_left _)
    · rw [norm_mul, norm_div, Real.norm_natCast]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hb n z) (by positivity))
        (norm_nonneg _)
    · simp_rw [fun z => (he z).tsum_eq]
      exact (hf.norm.mul hX.rexp).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine hs.congr_fun fun n => ?_
  simp only [← mul_div_assoc, integral_div, P, Finset.mul_sum]
  refine congrArg (· / (n.factorial : ℝ)) ?_
  exact (integral_finsetSum _ fun f _ =>
    (hf.mul (hp n f)).integrable_of_hasCompactSupport (.of_compactSpace _)).symm

theorem integral_exp (hx : ∀ s, Continuous (fun z => x z s)) (hf : Continuous F) :
    HasSum (fun n : ℕ => (∑ f : Fin n → S, ∫ z, F z * (∏ i, x z (f i)) ∂μ) / n.factorial)
      (∫ z, F z * exp (∑ s, x z s) ∂μ) := by
  have hs := integrate (μ := μ) (G := fun z => exp (∑ s, x z s)) hx hf
    (fun _ _ _ => 1) (fun _ _ => continuous_const) (by simp) fun z => by
      simpa only [power, one_mul] using Critical.exp_series (∑ s, x z s)
  simpa only [one_mul] using hs

variable [DecidableEq S]

theorem assign_le_one {J : Type} [Fintype J] (f : J → S) (x : S → ℝ) (w : S → Bool) :
    assign f x w ≤ 1 :=
  (single_le_sum (f := assign f x) (fun w _ => assign_nonneg _ _ w) (mem_univ w)).trans_eq
    (sum_assign _ _)

theorem integral_mass (hx : ∀ s, Continuous (fun z => x z s)) (hf : Continuous F)
    (w : S → Bool) :
    HasSum (fun n : ℕ => (∑ f : Fin n → S, ∫ z,
      F z * (assign f (x z) w * ∏ i, x z (f i)) ∂μ) / n.factorial)
      (∫ z, F z * (∏ s, mass (x z s) (w s)) ∂μ) := by
  refine integrate hx hf (fun _ f z => assign f (x z) w)
    (fun _ f => continuous_assign f hx w) (fun n f z => ?_) (fun z => expansion _ _)
  rw [Real.norm_of_nonneg (assign_nonneg ..)]
  exact assign_le_one ..

end Coin

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth
end
