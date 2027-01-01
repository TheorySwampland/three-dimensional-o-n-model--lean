module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Axis.Statement
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith

/-! Recover a compactly supported scalar function from its second derivative and the positive ramp. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Axis

open QFTInfra.Foundation (Point)
open MeasureTheory Set Filter Metric
open scoped Topology

variable {μ : Measure (Point 2)} {D : Fin 7 → Point 2 → Point 2 → ℝ}
    {K : Point 2 → Point 2 → ℝ} {x w z : Point 2} {A : ℝ}

theorem second {f g h : ℝ → ℝ} (a : ℝ) (df : ∀ t, HasDerivAt f (g t) t)
    (dg : ∀ t, HasDerivAt g (h t) t) (hc : Continuous h)
    (hs : ∀ t, 1 < |t| → f t = 0 ∧ g t = 0 ∧ h t = 0) :
    (∫ t, max (a-t) 0 * h t) = f a := by
  let F (t : ℝ) := f t + (a-t)*g t
  let H (t : ℝ) := (a-t)*h t
  have h₁ : ∀ t ∈ Iic a, HasDerivAt F (H t) t := by
    intro t _
    have he := (df t).add (((hasDerivAt_const t a).sub (hasDerivAt_id' t)).mul (dg t))
    simp only [zero_sub,neg_mul,one_mul,add_neg_cancel_left] at he
    exact he
  have h₂ : Integrable H := by
    have hi : Continuous H := (continuous_const.sub continuous_id').mul hc
    apply hi.integrable_of_hasCompactSupport
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1:ℝ)) (b := 1)) ?_
    intro t ht
    by_contra hn
    have ha : 1 < |t| := lt_of_not_ge (fun h => hn (abs_le.mp h))
    exact ht (by unfold H; rw [(hs t ha).2.2,mul_zero])
  have h₃ : Tendsto F atBot (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_lt_atBot (-1:ℝ)] with t ht
    have hh := hs t (lt_abs.mpr (.inr (by linarith only [ht])))
    simp [F,hh.1,hh.2.1]
  have he := integral_Iic_of_hasDerivAt_of_tendsto' h₁ h₂.integrableOn h₃
  have eq : (fun t => max (a-t) 0*h t) = (Iic a).indicator H := by
    funext t
    by_cases ht : t ≤ a
    · rw [indicator_of_mem (mem_Iic.mpr ht),max_eq_left (sub_nonneg.mpr ht)]
    rw [indicator_of_notMem (show t ∉ Iic a from ht),
      max_eq_right (sub_nonpos.mpr (le_of_not_ge ht)),zero_mul]
  rw [eq,integral_indicator measurableSet_Iic,he]
  simp [F]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Axis
end
