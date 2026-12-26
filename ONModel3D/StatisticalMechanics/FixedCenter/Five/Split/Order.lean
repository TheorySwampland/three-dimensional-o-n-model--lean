module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Split.Average
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Correlation

/-! Expectation comparison for increasing readings under a pair of densities satisfying the lattice inequality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Split

open MeasureTheory LeeYang PhaseDiagram Finset
open Moderate.Coupling (tableSum tableSum_pos complement integral_complement)
open Moderate.Exchange (tableRatio tableGain one_le_tableRatio continuous_tableRatio)
open scoped unitInterval

variable {V E : Type} [Fintype V] [Fintype E] {d : V → ℝ} {u v : E → V} {J s : E → ℝ}
  {f g : (V → ℝ) → ℝ}

open Transport (Cross)
variable {U : (V → ℝ) → ℝ}

theorem avg_cross_pos (h : Box d) (hf : Weight d f) (hg : Weight d g)
    (hc : Cross (Set.Icc 0 d) f g) (hU : Continuous U) (hu : Monotone U)
    (hp : ∀ w ∈ Set.Icc 0 d, 0 ≤ U w) :
    avg d g U ≤ avg d f U := by
  have h₁ : ContinuousOn (fun w => g w * U w) (Set.Icc 0 d) :=
    (hg.cont.mul hU).continuousOn
  have h₂ : ContinuousOn (fun w => f w * U w) (Set.Icc 0 d) :=
    (hf.cont.mul hU).continuousOn
  have ht := Heat.four_box h.pos hf.cont.continuousOn h₁ h₂ hg.cont.continuousOn
    (fun w hw => (hf.pos w hw).le)
    (fun w hw => mul_nonneg (hg.pos w hw).le (hp w hw))
    (fun w hw => mul_nonneg (hf.pos w hw).le (hp w hw)) (fun w hw => (hg.pos w hw).le)
    (fun w hw z hz => by
      rw [← mul_assoc,mul_right_comm (f (w ⊔ z))]
      exact mul_le_mul (hc w hw z hz) (hu le_sup_right) (hp z hz)
        ((mul_pos (hf.pos w hw) (hg.pos z hz)).le.trans (hc w hw z hz)))
  rw [Heat.integral_box_of_continuousOn h.pos hf.cont.continuousOn,
    Heat.integral_box_of_continuousOn h.pos h₁,Heat.integral_box_of_continuousOn h.pos h₂,
    Heat.integral_box_of_continuousOn h.pos hg.cont.continuousOn] at ht
  rw [avg,avg,hg.integral h hU.continuousOn,hf.integral h hU.continuousOn,
    div_le_div_iff₀ (hg.mass_pos h) (hf.mass_pos h)]

  have hd := prod_pos (s := univ) fun i _ => h.pos i
  refine le_of_mul_le_mul_left ?_ (mul_pos hd hd)
  unfold mass x
  linarith only [ht]

theorem avg_cross (h : Box d) (hf : Weight d f) (hg : Weight d g)
    (hc : Cross (Set.Icc 0 d) f g) (hU : Continuous U) (hu : Monotone U) :
    avg d g U ≤ avg d f U := by
  have hc' : Continuous (fun w => U w - U 0) := hU.sub continuous_const
  have hh := avg_cross_pos h hf hg hc hc'
    (fun _ _ h => sub_le_sub (hu h) le_rfl)
    (fun _ hw => sub_nonneg.mpr (hu hw.1))
  rw [hf.sub (U := U) (W := fun _ => U 0) h hU.continuousOn continuousOn_const,
    hg.sub (U := U) (W := fun _ => U 0) h hU.continuousOn continuousOn_const,
    hf.const h,hg.const h] at hh
  linarith only [hh]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Split
end
