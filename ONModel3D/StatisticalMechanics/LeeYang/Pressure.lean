module

public import ONModel3D.StatisticalMechanics.LeeYang.Potential
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Laplace
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Differentiation in the two source parameters of ising-ii/center.md,
lines 20–35, and the normalized covariance in continuity/last-axis.md,
lines 22–34. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open MeasureTheory

variable {I : Type*} [Fintype I] {N : ℕ+} {H F G : (I → Spin N) → ℝ}

theorem partition_pos (hH : Continuous H) : 0 < partition H :=
  integral_exp_pos (hH.rexp.integrable_of_hasCompactSupport (.of_compactSpace _))

theorem partition_deriv (hH : Continuous H) (hF : Continuous F) (t : ℝ) :
    HasDerivAt (fun s : ℝ => partition (fun σ => H σ + s * F σ))
      (∫ σ, F σ * Real.exp (H σ + t * F σ) ∂prior I N) t := by
  simp only [partition, Real.exp_add]
  exact PhaseDiagram.Laplace.hasDerivAt_integral (prior I N) ⟨_, hH.rexp⟩ ⟨F, hF⟩ t

theorem log_partition_deriv (hH : Continuous H) (hF : Continuous F) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.log (partition (fun σ => H σ + s * F σ)))
      (mean (fun σ => H σ + t * F σ) F) t :=
  (partition_deriv hH hF t).log (partition_pos (hH.add (continuous_const.mul hF))).ne'

theorem mean_deriv (hH : Continuous H) (hF : Continuous F) (hG : Continuous G) (t : ℝ) :
    HasDerivAt (fun s : ℝ => mean (fun σ => H σ + s * G σ) F)
      (covariance (fun σ => H σ + t * G σ) F G) t := by
  have hn : HasDerivAt (fun s : ℝ => ∫ σ, F σ * Real.exp (H σ + s * G σ) ∂prior I N)
      (∫ σ, F σ * G σ * Real.exp (H σ + t * G σ) ∂prior I N) t := by
    simpa only [ContinuousMap.coe_mk, Real.exp_add, mul_assoc, mul_left_comm, mul_comm] using
      PhaseDiagram.Laplace.hasDerivAt_integral (prior I N)
        ⟨fun σ => F σ * Real.exp (H σ), hF.mul hH.rexp⟩ ⟨G, hG⟩ t
  have hp : partition (fun σ => H σ + t * G σ) ≠ 0 :=
    (partition_pos (hH.add (continuous_const.mul hG))).ne'
  have h := hn.fun_div (partition_deriv hH hG t) hp
  rw [sq, sub_div, mul_div_mul_right _ _ hp, ← div_mul_div_comm] at h
  exact h

theorem mean_add_const (H F : (I → Spin N) → ℝ) (r : ℝ) :
    mean (fun σ => H σ + r) F = mean H F := by
  simp only [mean, partition, Real.exp_add, ← mul_assoc, integral_mul_const]
  exact mul_div_mul_right _ _ (Real.exp_pos r).ne'

theorem covariance_add_const (H F G : (I → Spin N) → ℝ) (r : ℝ) :
    covariance (fun σ => H σ + r) F G = covariance H F G := by
  simp only [covariance, mean_add_const]

theorem covariance_comm (H F G : (I → Spin N) → ℝ) : covariance H F G = covariance H G F := by
  simp only [covariance, mul_comm]

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
end
