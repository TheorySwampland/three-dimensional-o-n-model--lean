module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Multilinear
public import Mathlib.Analysis.Analytic.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A factor of two at each degree only halves the available
radius. The complex sum agrees with the original germ. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar

open Filter
open scoped Topology

open Complex
open scoped ComplexConjugate

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

open scoped ENNReal NNReal

theorem radius (p : FormalMultilinearSeries ℝ E F)
    (q : FormalMultilinearSeries ℂ (Hull E) (Hull F)) (hp : 0 < p.radius)
    (hq : ∀ n, ‖q n‖ ≤ 2^n * ‖p n‖) : 0 < q.radius := by
  obtain ⟨r,hr,h⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp
  have hr' := ENNReal.coe_pos.mp hr
  obtain ⟨C,_,hC⟩ := p.norm_mul_pow_le_of_lt_radius h
  refine (ENNReal.coe_pos.mpr (show (0:ℝ≥0) < r/2 by positivity)).trans_le
    (q.le_radius_of_bound C fun n => ?_)
  refine (mul_le_mul_of_nonneg_right (hq n) (by positivity : 0 ≤ ((↑(r/2:ℝ≥0)):ℝ)^n)).trans ?_
  rw [mul_comm _ ‖p n‖,mul_assoc,← mul_pow,NNReal.coe_div,NNReal.coe_ofNat,
    mul_div_cancel₀ _ two_ne_zero]
  exact hC n

theorem germ [CompleteSpace F] {f : E → F} (h : AnalyticAt ℝ f 0) :
    ∃ g : Hull E → Hull F, AnalyticAt ℂ g 0 ∧
      ∀ᶠ x in 𝓝 (0:E), g (embed E x) = embed F (f x) := by
  obtain ⟨p,hp⟩ := h
  choose q hq he using fun n => term n (p n)
  let T : FormalMultilinearSeries ℂ (Hull E) (Hull F) := q
  have ht := (T.hasFPowerSeriesOnBall (radius p T hp.radius_pos hq)).hasFPowerSeriesAt
  refine ⟨T.sum,ht.analyticAt,?_⟩
  have hh : Tendsto (embed E) (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using (embed E).continuous.tendsto 0
  filter_upwards [hp.eventually_hasSum,hh.eventually ht.eventually_hasSum] with x hx hy
  rw [zero_add] at hx hy
  exact hy.unique ((hx.mapL (embed F)).congr_fun (fun n => he n x))


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar
end
