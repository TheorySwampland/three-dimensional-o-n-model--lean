module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Split.Order

/-! Gibbs' variational inequality for two positive readings on a fixed box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Split

open MeasureTheory LeeYang PhaseDiagram Finset
open Moderate.Coupling (tableSum tableSum_pos complement integral_complement)
open Moderate.Exchange (tableRatio tableGain one_le_tableRatio continuous_tableRatio)
open scoped unitInterval

variable {V E : Type} [Fintype V] [Fintype E] {d : V → ℝ} {u v : E → V} {J s : E → ℝ}
  {f g : (V → ℝ) → ℝ}

variable {U : (V → ℝ) → ℝ}

theorem avg_quot (h : Box d) (hf : Weight d f) (hg : Weight d g) :
    avg d f (fun w => g w / f w) = mass d g / mass d f := by
  have hc : ContinuousOn (fun w => g w / f w) (Set.Icc 0 d) :=
    hg.cont.continuousOn.div hf.cont.continuousOn fun w hw => (hf.pos w hw).ne'
  rw [avg,hf.integral h hc]
  exact congrArg (· / mass d f) (integral_congr_ae (Filter.Eventually.of_forall fun q =>
    mul_div_cancel₀ _ (hf.pos _ (h.mem q)).ne'))

theorem variation (h : Box d) (hf : Weight d f) (hg : Weight d g)
    (hc : ContinuousOn U (Set.Icc 0 d)) (he : ∀ w ∈ Set.Icc 0 d, f w * Real.exp (U w) ≤ g w) :
    avg d f U ≤ Real.log (mass d g / mass d f) := by
  let Z := mass d g / mass d f
  have hZ : 0 < Z := div_pos (hg.mass_pos h) (hf.mass_pos h)
  have hq : ContinuousOn (fun w => g w / f w) (Set.Icc 0 d) :=
    hg.cont.continuousOn.div hf.cont.continuousOn fun w hw => (hf.pos w hw).ne'

  have h₁ : avg d f (fun w => U w - Real.log Z) ≤
      avg d f (fun w => Z⁻¹ * (g w / f w) - 1) := by
    refine hf.mono h (hc.sub continuousOn_const)
      ((continuousOn_const.mul hq).sub continuousOn_const) fun w hw => ?_
    have hl := Real.add_one_le_exp (U w - Real.log Z)
    rw [Real.exp_sub,Real.exp_log hZ] at hl
    rw [inv_mul_eq_div,le_sub_iff_add_le]
    exact hl.trans (div_le_div_of_nonneg_right
      ((le_div_iff₀' (hf.pos _ hw)).mpr (he w hw)) hZ.le)
  rw [hf.sub (U := U) (W := fun _ => Real.log Z) h hc continuousOn_const,
    hf.sub (U := fun w => Z⁻¹ * (g w/f w)) (W := fun _ => 1) h
      (continuousOn_const.mul hq) continuousOn_const,avg_mul,hf.const h,hf.const h,
    avg_quot h hf hg,show Z⁻¹ * (mass d g / mass d f) = 1 from inv_mul_cancel₀ hZ.ne',
    sub_self,sub_nonpos] at h₁
  exact h₁

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Split
end
