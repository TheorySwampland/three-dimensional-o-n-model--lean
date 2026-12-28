module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Increment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Estimate
import Mathlib.Tactic.FieldSimp

/-! Charge for adding Gaussian reports to a fixed table of pins and
Gaussian reports. Forecasts use both families of observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher

open MeasureTheory StatisticalMechanics StatisticalMechanics.FixedCenter.Five
open NonGaussian.Bridge NonGaussian.Bridge.Prediction
open Stress.Fixed.Construction.Posterior
open Window.Bridge (UsesPins)
open Window.Bridge.Channel (Data extend)

variable {I E K L : Type} [Fintype I] [Fintype E] [Fintype K] [Fintype L] [DecidableEq I]
    (A : Bridge.Channel I K) (B : Bridge.Channel I L)
    (g : NonGaussian.Bridge.Graph I E) (S : Finset I)

def change (q : Data I (K ⊕ L)) :=
  (A.join B).logRatio g S q - A.logRatio g S (q.1,q.2 ∘ Sum.inl)

theorem change_pins : UsesPins S (change A B g S) := by
  intro ξ η y
  unfold change
  rw [(A.join B).logRatio_pins g S ξ η, A.logRatio_pins g S ξ η]

theorem change_meas : Measurable (change A B g S) :=
  ((A.join B).logRatio_meas g S).sub ((A.logRatio_meas g S).comp
    (measurable_fst.prodMk (Measurable.of_eval fun _ =>
      (measurable_pi_apply _).comp measurable_snd)))

theorem change_eq (p : Data I K) (z : L → ℝ) :
    change A B g S (extend p z) =
      Real.log (Heat.density (A.family g S p).toMeasure (B.input S p.1) 1 z /
        Heat.pdf 1 0 z) := by
  rw [A.scale_density]
  have he := Heat.pdf_pos one_pos (0 : L → ℝ) z
  have hp := A.ratio_pos g S p
  have hq := (A.join B).ratio_pos g S (extend p z)
  rw [show (A.join B).ratio g S (extend p z) * Heat.pdf 1 0 z / A.ratio g S p /
    Heat.pdf 1 0 z = (A.join B).ratio g S (extend p z) / A.ratio g S p by field_simp,
    Real.log_div hq.ne' hp.ne']
  rfl

def prediction (j : L) (q : Data I (K ⊕ L)) :=
  B.amp j ^ 2 * (A.join B).value g S (coord (B.color j) (B.atSite j)) q ^ 2

theorem prediction_integrable (j : L) :
    Integrable (prediction A B g S j) ((A.join B).joint g S).toMeasure :=
  ((A.join B).value_integrable g S (coord_cont _ _) (Bridge.Channel.coord_bound _ _) 2).const_mul _

private theorem along (p : Data I K) (j : L) (q : Precision.Sample (I → Spin 2) L) :
    prediction A B g S j (extend p (Precision.report (B.scalar S p.1) q)) =
      Precision.mean (A.family g S p) (B.scalar S p.1) (B.scalar S p.1 j) q ^ 2 := by
  have he := A.successive B g S p.1 p.2
    (fun σ => B.amp j * coord (B.color j) (B.atSite j) σ) q
  change Precision.mean (A.family g S p) (B.scalar S p.1) (B.scalar S p.1 j) q = _ at he
  rw [he]
  simp only [prediction, Bridge.Channel.value, Bridge.Channel.extend, Bridge.Channel.forecast,
    integral_const_mul, mul_pow]

private theorem given_integrable (p : Data I K) (j : L) :
    Integrable (fun z => prediction A B g S j (extend p z))
      (Heat.observed (A.family g S p).toMeasure (B.input S p.1) 1) := by
  have hm := (B.input_cont S p.1).measurable
  let := Heat.probability_observed (A.family g S p).toMeasure hm 1
  have ht : Measurable (fun z : L → ℝ => extend p z) :=
    measurable_const.prodMk (Bridge.Joined.measurable_both measurable_const measurable_id)
  have hc := (A.join B).forecast_cont g S (coord_cont (B.color j) (B.atSite j))
  refine Integrable.of_bound (((hc.measurable.comp ht).pow_const 2).const_mul
    (B.amp j ^ 2)).aestronglyMeasurable (B.amp j ^ 2) (ae_of_all _ fun z => ?_)
  rw [prediction, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_pow]
  refine mul_le_of_le_one_right (sq_nonneg _) ?_
  exact pow_le_one₀ (abs_nonneg _) ((A.join B).forecast_bound g S _ _
    (Bridge.Channel.coord_bound _ _))

private theorem given_le (p : Data I K) :
    let μ := Heat.observed (A.family g S p).toMeasure (B.input S p.1) 1
    (∫ z, change A B g S (extend p z) ∂μ) ≤
      (∫ z, ∑ j, prediction A B g S j (extend p z) ∂μ) / 2 := by
  dsimp only
  have hm := Heat.measurable_read (B.input_cont S p.1).measurable 1
  have ht : Measurable (fun z : L → ℝ => extend p z) :=
    measurable_const.prodMk (Bridge.Joined.measurable_both measurable_const measurable_id)
  have he : (∫ z, change A B g S (extend p z)
      ∂Heat.observed (A.family g S p).toMeasure (B.input S p.1) 1) =
      charge (A.family g S p) (B.scalar S p.1) := by
    have hf : Measurable (fun z : L → ℝ => change A B g S (extend p z)) :=
      (change_meas A B g S).comp ht
    rw [Heat.observed, integral_map hm.aemeasurable hf.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun _ => change_eq A B g S p _)
  rw [he, integral_finsetSum _ (fun j _ => given_integrable A B g S p j)]
  refine (charge_le _ (B.scalar_cont S p.1)).trans_eq ?_
  apply congrArg (· / 2)
  refine Finset.sum_congr rfl fun j _ => ?_
  have hc := (A.join B).forecast_cont g S (coord_cont (B.color j) (B.atSite j))
  have hf : Measurable (fun z : L → ℝ => prediction A B g S j (extend p z)) :=
    ((hc.measurable.comp ht).pow_const 2).const_mul _
  rw [Heat.observed, integral_map hm.aemeasurable hf.aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ fun q => (along A B g S p j q).symm)

private theorem diff_nonneg {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (u v : Ω → ℝ) (hu : Integrable u μ)
    (h : (∫ z, v z ∂μ) ≤ (∫ z, u z ∂μ) / 2) :
    0 ≤ ∫ z, u z / 2 - v z ∂μ := by
  by_cases hv : Integrable v μ
  · rw [integral_sub (hu.div_const _) hv, integral_div]
    exact sub_nonneg.mpr h
  rw [integral_undef]
  intro hi
  exact hv (((hu.div_const 2).sub hi).congr (ae_of_all _ fun z => sub_sub_cancel _ _))

theorem change_le (hi : Integrable (change A B g S) ((A.join B).joint g S).toMeasure) :
    (∫ q, change A B g S q ∂((A.join B).joint g S).toMeasure) ≤
      (∑ j, B.amp j ^ 2 * (A.join B).estimate g S (coord (B.color j) (B.atSite j)) 2) / 2 := by
  have hs : Integrable (fun q => ∑ j, prediction A B g S j q)
      ((A.join B).joint g S).toMeasure :=
    integrable_finsetSum _ fun j _ => prediction_integrable A B g S j
  have he : (∫ q, ∑ j, prediction A B g S j q ∂((A.join B).joint g S).toMeasure) =
      ∑ j, B.amp j ^ 2 * (A.join B).estimate g S (coord (B.color j) (B.atSite j)) 2 := by
    rw [integral_finsetSum _ (fun j _ => prediction_integrable A B g S j)]
    simp only [prediction,integral_const_mul,Bridge.Channel.estimate]
  have hi' : Integrable (fun q => (∑ j, prediction A B g S j q) / 2 - change A B g S q)
      ((A.join B).joint g S).toMeasure := (hs.div_const 2).sub hi
  rw [← he, ← integral_div, ← sub_nonneg, ← integral_sub (hs.div_const _) hi,
    A.extend_integral B g S hi']
  exact integral_nonneg fun p => diff_nonneg _ _ _
    (integrable_finsetSum _ fun j _ => given_integrable A B g S p j) (given_le A B g S p)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher
end
