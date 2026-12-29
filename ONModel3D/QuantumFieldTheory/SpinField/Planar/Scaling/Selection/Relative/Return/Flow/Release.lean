module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Flow.Polarization
import Mathlib.Tactic.Ring

/-! Turn the whole report on from zero precision. The covariance
splits into the residual and a sum over the actual scalar readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Flow

open Filter MeasureTheory StatisticalMechanics.FixedCenter.Five
open Stress.Fixed.Construction.Posterior.Precision
open scoped Topology

variable {Ω K : Type} [MeasurableSpace Ω] [Fintype K]
    [TopologicalSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω]
    {S : K → Ω → ℝ} {X Y Z : Ω → ℝ}

private theorem mean_zero (μ : ProbabilityMeasure Ω) (hx : Continuous X) (p : Sample Ω K) :
    mean μ (0 : K → Ω → ℝ) X p = ∫ x, X x ∂μ.toMeasure := by
  have hc (q : Sample Ω K) : mean μ (0 : K → Ω → ℝ) X q = mean μ 0 X p := by
    change (∫ x, X x ∂post μ 0 (report 0 q)) = ∫ x, X x ∂post μ 0 (report 0 p)
    rw [post_eq_zero μ 0 (report 0 q) (report 0 p) (fun _ => Or.inr rfl)]
  rw [← integral_mean μ (S := (0 : K → Ω → ℝ)) (fun _ => continuous_const) hx]
  symm
  exact (integral_congr_ae (μ := μ.toMeasure.prod (Heat.noise K))
    (ae_of_all _ fun q => hc q)).trans (by rw [integral_const,probReal_univ,one_smul])

theorem base (μ : ProbabilityMeasure Ω) (hx : Continuous X) (hy : Continuous Y) :
    remainder μ (0 : K → Ω → ℝ) X Y = covariance μ.toMeasure X Y := by
  simp only [remainder,cov,mean_zero μ (hx.mul hy),mean_zero μ hx,mean_zero μ hy,
    integral_const,probReal_univ,one_smul]
  rfl

omit [TopologicalSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω] [MeasurableSpace Ω]
    [Fintype K] in
private theorem start (S : K → Ω → ℝ) : scale S 0 = 0 := by
  funext i x
  simp [scale]

omit [MeasurableSpace Ω] [Fintype K] [CompactSpace Ω] [OpensMeasurableSpace Ω] in
theorem signal_continuous (hs : ∀ i, Continuous (S i)) (t : ℝ) (i : K) :
    Continuous (scale S t i) := continuous_const.mul (hs i)

private theorem single (μ : ProbabilityMeasure Ω) (hs : ∀ i, Continuous (S i))
    (hx : Continuous X) :
    (∫ t in (0:ℝ)..1, ∑ i, cross μ (scale S t) X (S i)) =
      risk μ (0 : K → Ω → ℝ) X - risk μ S X := by
  let T := scale S
  have hz : T 0 = 0 := start _
  have ho : T 1 = S := by funext i x; simp [T,scale]
  have he (t) : reveal S (fun _ => true) t = T t := by
    funext i x
    simp [T,reveal,amplitude,scale]
  have hm := integral_mask μ hs hx (fun _ => true)
  simp only [he,ite_true] at hm
  have hd := gain_difference μ (S := T) (signal_continuous hs)
    (fun i => Or.inr (by rw [hz]; rfl)) hx
  rw [ho,hz] at hd
  rw [hz] at hm
  rw [← hm,← hd,risk_eq μ (S := (0 : K → Ω → ℝ)) (fun _ => continuous_const) hx,risk_eq μ hs hx]
  ring

theorem release (μ : ProbabilityMeasure Ω) (hs : ∀ i, Continuous (S i))
    (hx : Continuous X) (hy : Continuous Y) :
    covariance μ.toMeasure X Y - remainder μ S X Y =
      ∫ t in (0:ℝ)..1, ∑ i, response μ (scale S t) X Y (S i) := by
  let V (Z : Ω → ℝ) (t : ℝ) := ∑ i, cross μ (scale S t) Z (S i)
  have hi {Z : Ω → ℝ} (hz : Continuous Z) : IntervalIntegrable (V Z) volume 0 1 := by
    refine Continuous.intervalIntegrable (continuous_finsetSum _ fun i _ => ?_) _ _
    exact continuous_cross μ (S := scale S) (signal_continuous hs)
      (fun i x => Real.continuous_sqrt.mul continuous_const) hz (hs i)
  have he (t) : (∑ i, response μ (scale S t) X Y (S i)) =
      (V (X+Y) t - V X t - V Y t) / 2 := by
    simp only [V,fun i => split_cross μ (signal_continuous hs t) hx hy (hs i),
      ← Finset.sum_div,Finset.sum_sub_distrib]
  rw [← base (K := K) μ hx hy,split_risk μ (S := (0 : K → Ω → ℝ)) (fun _ => continuous_const) hx hy,
    split_risk μ hs hx hy]
  simp_rw [he]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_sub
    ((hi (hx.add hy)).sub (hi hx)) (hi hy),
    intervalIntegral.integral_sub (hi (hx.add hy)) (hi hx)]
  unfold V
  rw [single μ hs (hx.add hy),single μ hs hx,single μ hs hy]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Flow
end
