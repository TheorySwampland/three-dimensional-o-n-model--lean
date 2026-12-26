module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Weight
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Dependence
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Image
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Speed
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Result
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Conditional thermal variance of the weighted velocity, `centerstep/velocity.md`
(2). All estimates use the observation of the original squared radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat

open MeasureTheory ProbabilityTheory Set Transport

variable {ι : Type} [Fintype ι] {σ L : ℝ} {c : ℝ → ℝ}
local notation "E" => (ι → ℝ)
local notation "P" => ((ι → ℝ) × (ι → ℝ))
variable {π : Measure ((ι → ℝ) × (ι → ℝ))} [IsProbabilityMeasure π]
variable {m : ι → ℝ → ℝ} {B : ℝ}

/-- Weighted velocity at interpolation time `s`, expressed on the original pair. -/
def weightedSpeed (m : ι → ℝ → ℝ) (c : ℝ → ℝ) (s : ℝ) (u : P) : E :=
  weighted m (point s u) (speed c u)

/-- Conditional variance integrated over the noisy observation at time `s`. -/
def weightedLoss (π : Measure P) (m : ι → ℝ → ℝ) (c : ℝ → ℝ) (σ s : ℝ) : ℝ :=
  predictionLoss π (point s) (weightedSpeed m c s) σ

omit [Fintype ι] in
theorem weightedSpeed_bound (hm : WeightBound m B) (hc : RegularCost c L)
    (s : ℝ) (u : P) (i : ι) : |weightedSpeed m c s u i| ≤ L :=
  hm.weighted_bound _ (fun _ => hc.bound _) i

theorem measurable_weightedSpeed (hm : WeightBound m B) (hc : RegularCost c L) (s : ℝ) :
    Measurable (weightedSpeed (ι := ι) m c s) :=
  hm.measurable (continuous_point s).measurable hc.continuous_speed.measurable

theorem continuous_weightedLoss (hm : WeightBound m B) (hc : RegularCost c L)
    (π : Measure P) [IsProbabilityMeasure π] (hσ : 0 < σ) :
    Continuous (weightedLoss π m c σ) := by
  refine continuous_predictionLoss π (A := point) (B := weightedSpeed m c)
    (fun s => (continuous_point s).measurable) (measurable_weightedSpeed hm hc)
    (fun u => ?_) (fun u => ?_) (weightedSpeed_bound hm hc) hσ
  · unfold point
    fun_prop
  · refine continuous_pi fun i => ?_
    change Continuous fun s => m i (point s u i) * speed c u i
    exact ((hm.continuous i).comp (show Continuous (fun s => point s u i) by
      unfold point; fun_prop)).mul continuous_const

theorem weightedLoss_le (hm : WeightBound m B) (hc : RegularCost c L)
    (hi : Integrable id π) (hσ : 0 < σ) (s : ℝ) :
    weightedLoss π m c σ s ≤
      2 * loss π c σ s + 4 * B^2 * σ^2 * (∫ u, cost c u ∂π) := by
  rw [loss_as_prediction]
  refine (predictionLoss_weighted π hm (continuous_point s).measurable
    hc.continuous_speed.measurable (L := L) (fun _ _ => hc.bound _) hσ).trans ?_
  refine add_le_add le_rfl ?_
  exact (mul_le_mul_of_nonneg_left (integral_speed_sq_le hc hi)
    (show 0 ≤ 2 * B^2 * σ^2 by positivity)).trans_eq (by ring)

theorem integral_weightedLoss_le (hm : WeightBound m B) (hc : RegularCost c L)
    (hi : Integrable id π) (hσ : 0 < σ) :
    (∫ s in (0 : ℝ)..1, weightedLoss π m c σ s) ≤
      2 * (∫ s in (0 : ℝ)..1, loss π c σ s) +
        4 * B^2 * σ^2 * (∫ u, cost c u ∂π) := by
  have he := (continuous_weightedLoss hm hc π hσ).intervalIntegrable (μ := volume) 0 1
  have hl := ((continuous_loss hc hσ π).const_mul 2).intervalIntegrable (μ := volume) 0 1
  have hj := intervalIntegral.integral_mono_on zero_le_one he
    (hl.add intervalIntegrable_const) (fun s _ => weightedLoss_le hm hc hi hσ s)
  simpa only [Pi.add_apply, intervalIntegral.integral_add hl intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, one_smul]
    using hj

theorem predictionLoss_eq_weightedLoss {g : E → E} {s : ℝ} (hg : Measurable g)
    (hb : ∀ x i, |g x i| ≤ L)
    (he : ∀ᵐ u ∂π, g (point s u) = weightedSpeed m c s u) (hσ : 0 < σ) :
    predictionLoss (π.map (point s)) id g σ = weightedLoss π m c σ s :=
  predictionLoss_map (continuous_point s).measurable hg hb
    (he.mono fun _ h => h.symm) hσ

variable [DecidableEq ι] {d : ι → ℝ} {k J : ℝ}
    {μ ν : Measure (ι → ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {p q a b : (ι → ℝ) → ℝ} {Sp Sq : (ι → ℝ) → ι → ℝ}

omit [IsProbabilityMeasure π] in
theorem thermal (hd : ∀ i, 0 < d i) (hp : HasDensity (Icc 0 d) p μ)
    (hq : HasDensity (Icc 0 d) q ν) (h : Cross (Icc 0 d) p q)
    (hSp : LogSlope d p Sp) (hSq : LogSlope d q Sq)
    (hc : RegularCost c L) (hB : SlopeBound d Sp Sq L k a b)
    (hJ : (∫ x, a x ∂μ) + (∫ y, b y ∂ν) ≤ J)
    (hπ : IsOptimal μ ν (cost c) π) (hm : WeightBound m B) (hσ : 0 < σ) :
    (∫ s in (0 : ℝ)..1, weightedLoss π m c σ s) ≤
      σ ^ 2 * ((4 * k + 4 * B^2) * (∫ u, cost c u ∂π) + 2 * J) := by
  have := hπ.toIsPlan.probability
  have hi := first_moment_compact isCompact_Icc (hp.ae_mem measurableSet_Icc)
  have hj := first_moment_compact isCompact_Icc (hq.ae_mem measurableSet_Icc)
  have hiπ : Integrable id π :=
    (hπ.toIsPlan.integrable_fst hi).prodMk (hπ.toIsPlan.integrable_snd hj)
  refine (integral_weightedLoss_le hm hc hiπ hσ).trans ?_
  linarith only [loss_le_of_bound hd hp hq h hSp hSq hc hB hJ hπ hσ]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat
end
