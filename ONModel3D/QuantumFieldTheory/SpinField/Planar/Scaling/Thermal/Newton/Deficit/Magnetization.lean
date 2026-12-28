module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Deficit.Series
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Projection
import ONModel3D.StatisticalMechanics.LeeYang.Pressure

/-! The one-source Lee–Yang bound at unit strength. The profile
itself can include an arbitrary nonnegative multiplier. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Deficit

open MeasureTheory Filter StatisticalMechanics.LeeYang
open NonGaussian.LeeYang (momentCoeff HasSplitApproximation approximation_of_admits)

variable {I : Type} [Fintype I] {H X : (I → Spin 2) → ℝ}

private theorem exp_sum (hX : Continuous X) {F : (I → Spin 2) → ℝ} (hF : Continuous F) :
    HasSum (fun n : ℕ => (∫ σ, X σ ^ n * F σ ∂prior I 2) / n.factorial)
      (∫ σ, Real.exp (X σ) * F σ ∂prior I 2) := by
  have he (s : ℝ) : HasSum (fun n : ℕ => s ^ n / n.factorial) (Real.exp s) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp s
  have h := hasSum_integral_of_dominated_convergence (μ := prior I 2)
    (F := fun (n : ℕ) σ => X σ ^ n / n.factorial * F σ)
    (f := fun σ => Real.exp (X σ) * F σ)
    (fun n σ => ‖X σ‖ ^ n / n.factorial * ‖F σ‖)
    (fun n => (((hX.pow n).div_const _).mul hF).aestronglyMeasurable)
    (fun n => .of_forall fun σ => by simp)
    (.of_forall fun σ => (he _).summable.mul_right _)
    (by
      simp_rw [tsum_mul_right,(he _).tsum_eq]
      exact (hX.norm.rexp.mul hF.norm).integrable_of_hasCompactSupport (.of_compactSpace _))
    (.of_forall fun σ => (he _).mul_right _)
  refine h.congr_fun fun n => ?_
  rw [← integral_div]
  exact integral_congr_ae (.of_forall fun σ => by ring)

theorem magnetization (hH : Continuous H) (hX : Continuous X)
    (hs : HasSplitApproximation (fun n => mean H (fun σ => X σ ^ n))) :
    mean H (fun σ => X σ ^ 2) -
      (3 * mean H (fun σ => X σ ^ 2) ^ 2 - mean H (fun σ => X σ ^ 4)) / 6 ≤
        mean (fun σ => H σ + X σ) X := by
  let m (n : ℕ) := mean H (fun σ => X σ ^ n)
  let Z := partition (fun σ => H σ + X σ)
  let M := ∫ σ, X σ * Real.exp (H σ + X σ) ∂prior I 2
  have hp : 0 < Z := partition_pos (hH.add hX)
  have hz : HasSum (momentCoeff m) (Z / partition H) := by
    have he : Z = ∫ σ, Real.exp (X σ) * Real.exp (H σ) ∂prior I 2 := by
      simp only [Z,partition,Real.exp_add,mul_comm]
    rw [he]
    refine ((exp_sum hX hH.rexp).div_const _).congr_fun fun n => ?_
    simp only [momentCoeff,m,mean]
    exact div_right_comm _ _ _
  have hd : HasSum (fun n : ℕ => (n : ℝ) * momentCoeff m n) (M / partition H) := by
    have he : M = ∫ σ, Real.exp (X σ) * (X σ * Real.exp (H σ)) ∂prior I 2 := by
      refine integral_congr_ae (.of_forall fun σ => ?_)
      simp only [Real.exp_add]
      ring
    rw [he, ← hasSum_nat_add_iff' 1, Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
    refine ((exp_sum hX (F := fun σ => X σ * Real.exp (H σ)) (hX.mul hH.rexp)).div_const _).congr_fun fun n => ?_
    have hi : (∫ σ, X σ ^ n * (X σ * Real.exp (H σ)) ∂prior I 2) =
        ∫ σ, X σ ^ (n+1) * Real.exp (H σ) ∂prior I 2 := by simp only [pow_succ,mul_assoc]
    simp only [hi,momentCoeff,m,mean,Nat.factorial_succ,Nat.cast_mul]
    rw [div_right_comm]
    have hne : ((n+1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  have hb := derivative_bound hs hz (div_pos hp (partition_pos hH)) hd
  rw [div_div_div_cancel_right₀ (partition_pos hH).ne'] at hb
  exact hb

theorem projection_bound (hH : Admits 0 H) {h : I → ℝ} (hh : ∀ x, 0 ≤ h x) :
    mean H (fun σ => projection h 0 σ ^ 2) -
      (3 * mean H (fun σ => projection h 0 σ ^ 2) ^ 2 -
        mean H (fun σ => projection h 0 σ ^ 4)) / 6 ≤
          mean (fun σ => H σ + projection h 0 σ) (projection h 0) :=
  magnetization hH.1 (continuous_projection _ _) (approximation_of_admits hH hh)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Deficit
