module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Passage.Slice
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify.Average

/-! Average the total prediction and the amplified logarithmic price on the interior time interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Passage

open MeasureTheory Set
open Split (Box avg plus minus law base)
open Heat (truncated weightedLoss)
open Coordinate (clip)
open Transport (IsPlan IsOptimal cost point energy Regular volumeDensity)
open Amplify (bad edge)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {u v : E → V} {J s₀ : E → ℝ} {D t b h Y : ℝ}
  {d : V → ℝ} {π : Measure ((V → ℝ) × (V → ℝ))}

variable {y : E → ℝ} {C CL ε L M K s : ℝ} {R J₀ : ℕ}


theorem Ready.mem (p : Ready u v J s₀ d D t b h Y π) :
    ∀ᵐ z ∂π, z ∈ Icc 0 d ×ˢ Icc 0 d :=
  p.opt.toIsPlan.ae_prod ((Split.plus_weight _ _ p.net.strength _ _).ae_mem p.box)
    ((Split.minus_weight _ _ p.net.strength _ _).ae_mem p.box)

theorem const_le (ht : 0 < t) (h : 0 ≤ M) : ∫ _ in Icc t (1-t), M ≤ M := by
  rw [setIntegral_const,Real.volume_real_Icc,smul_eq_mul]
  exact mul_le_of_le_one_left h (max_le (by linarith only [ht]) zero_le_one)

variable (p : Trial u v J s₀ d D t b h Y π y CL L K M R J₀ C ε)
include p

theorem Trial.price_integral :
    (∫ s in Icc t (1-t), price u v J y d L π s) ≤ M + (D+3)*Y := by
  have := p.plan.prob
  have hg := (p.slice t p.at_left).gain
  have hd := p.plan.net.nonneg
  have hy := p.plan.nonneg
  have hi : IntegrableOn (price u v J y d L π) (Icc t (1-t)) :=
    Amplify.integrable_price_map p.plan.net _ L p.plan.mem _ _
  have hj : IntegrableOn (fun _ => M + (D+2)*Y) (Icc t (1-t)) :=
    continuous_const.integrableOn_Icc
  refine (setIntegral_mono_on hi hj measurableSet_Icc (fun _ hs => p.price_le hs)).trans
    ((const_le p.plan.pos (by positivity)).trans ?_)
  linarith only [hy]

theorem Trial.work_integral :
    (∫ s in Icc t (1-t), work u v J y d b h π s) ≤
      ε*M + costFactor D CL C * R * (1+K)^2 * ((J₀:ℝ)+3) * Y := by
  have := p.plan.prob
  have hg := (p.slice t p.at_left).gain
  have hc := p.slack
  let α := costFactor D CL C * R * (1+K)^2
  have hf := zero_le_one.trans (factor_one p.plan.net.nonneg p.CLone p.Cpos.le)
  have hα : 0 ≤ α := by unfold α; positivity
  have hi : IntegrableOn (work u v J y d b h π) (Icc t (1-t)) :=
    Amplify.integrable_via p.plan.net _ _ p.plan.cut p.plan.mem _ _
  have hj : IntegrableOn (fun _ => ε*M) (Icc t (1-t)) := continuous_const.integrableOn_Icc
  have hk := (p.plan.integrableOn_sum J₀).const_mul α
  refine (setIntegral_mono_on hi (hj.add hk) measurableSet_Icc
    (fun _ hs => p.work_le hs)).trans ?_
  rw [integral_add' hj hk,integral_const_mul α,mul_assoc _ ((J₀:ℝ)+3)]
  exact add_le_add (const_le p.plan.pos (by positivity))
    (mul_le_mul_of_nonneg_left (p.plan.integral_sum_le J₀) hα)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Passage
end
