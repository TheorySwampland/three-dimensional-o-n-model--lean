module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.ReflectionKernel
public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-! Differentiation of bounded exponential tilts on compact spaces, via
the exponential in the Banach algebra of continuous functions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Laplace

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

theorem exp_apply (F : C(X,ℝ)) (x : X) : NormedSpace.exp F x = Real.exp (F x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.map_exp (ContinuousMap.evalAlgHom ℝ ℝ x)
    (ContinuousMap.evalCLM ℝ x).continuous F

theorem exp_smul_apply (F : C(X,ℝ)) (t : ℝ) (x : X) :
    NormedSpace.exp (t • F) x = Real.exp (t * F x) := by
  rw [exp_apply,ContinuousMap.smul_apply,smul_eq_mul]

variable [MeasurableSpace X] [OpensMeasurableSpace X] (ρ : Measure X) [IsFiniteMeasure ρ]

theorem hasDerivAt_integral (W D : C(X,ℝ)) (t : ℝ) :
    HasDerivAt (fun s => ∫ x, W x * Real.exp (s * D x) ∂ρ)
      (∫ x, D x * (W x * Real.exp (t * D x)) ∂ρ) t := by
  let L := ReflectionKernel.functional ρ W (ContinuousMap.id X)
  have h := L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' D t)
  have he (s : ℝ) : L (NormedSpace.exp (s • D)) =
      ∫ x, W x * Real.exp (s * D x) ∂ρ :=
    integral_congr_ae (Eventually.of_forall fun x => congrArg (W x * ·) (exp_smul_apply D s x))
  have hd : L (D * NormedSpace.exp (t • D)) =
      ∫ x, D x * (W x * Real.exp (t * D x)) ∂ρ := by
    apply integral_congr_ae
    filter_upwards with x
    change W x * (D x * NormedSpace.exp (t • D) x) = _
    rw [exp_smul_apply,mul_left_comm]
  simp only [Function.comp_def,he,hd] at h
  exact h

end Laplace

theorem abs_sub_le_of_hasDerivAt_unit {f g : ℝ → ℝ} {C : ℝ}
    (hf : ∀ t, HasDerivAt f (g t) t)
    (hc : ∀ t ∈ Set.Icc (0:ℝ) 1, |g t| ≤ C) : |f 1 - f 0| ≤ C := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t (_ : t ∈ Set.Icc (0:ℝ) 1) => (hf t).hasDerivWithinAt)
    (fun t ht => show ‖g t‖ ≤ C by rw [Real.norm_eq_abs]; exact hc t ht)
    (convex_Icc (0:ℝ) 1) (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  simpa [Real.norm_eq_abs] using h


theorem sub_le_mul_log_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a - b ≤ a * (Real.log a - Real.log b) := by
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hb ha)) ha.le
  rw [Real.log_div hb.ne' ha.ne',mul_sub,mul_sub,mul_div_cancel₀ _ ha.ne',mul_one] at h
  linarith

theorem abs_sub_le_of_log_bound {a b C D : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hA : a ≤ C) (hB : b ≤ C) (hd : |Real.log a - Real.log b| ≤ D) :
    |a - b| ≤ C * D := by
  have hD := (abs_nonneg _).trans hd
  apply abs_sub_le_iff.mpr
  constructor
  · exact (sub_le_mul_log_sub ha hb).trans
      ((mul_le_mul_of_nonneg_left (le_of_abs_le hd) ha.le).trans (mul_le_mul_of_nonneg_right hA hD))
  · rw [abs_sub_comm] at hd
    exact (sub_le_mul_log_sub hb ha).trans
      ((mul_le_mul_of_nonneg_left (le_of_abs_le hd) hb.le).trans (mul_le_mul_of_nonneg_right hB hD))


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
