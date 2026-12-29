module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Crown.Raw

/-! Pay the label Jacobian with the width of the common abscissa strip. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Crown

open Filter Set Real MeasureTheory
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Sweep.Inner.Polygon
open UniqueCFT.Geometry.Crown UniqueCFT.Geometry.Polygon
open Leakage (labels seam extent_bounds)

variable {S : Finset Sweep.Site → ℝ} {M w N r X x : ℝ} {n : ℕ}

theorem raw_integrable (hs : StripEntropy S M) (hn : 256 ≤ n) (w N r : ℝ) :
    IntegrableOn (raw S n r) (strip n w N) := by
  unfold strip
  have hm : Measurable (raw S n r) :=
    (measurable_raw S hn).comp ((measurable_const (a := r)).prodMk measurable_id)
  exact Integrable.of_bound hm.aestronglyMeasurable (area M n * r^2)
    (.of_forall fun _ => raw_bound hs n r _)

private theorem change_label (S : Finset Sweep.Site → ℝ) (hn : 256 ≤ n) (hw : 0 < w) (hr : 0 < r) :
    sideSpeed n w r/2 * mean S n w r =
      ∫ X in Icc (abscissa n w r (1/16)) (abscissa n w r (1/12)), raw S n r X := by
  rw [mean,Leakage.labels,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le
    (by norm_num : (1:ℝ)/16 ≤ 1/12),integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le
    (abscissa_mono hn hw hr (by norm_num)),abscissa_eq n w r (1/16),abscissa_eq n w r (1/12),
    ← intervalIntegral.smul_integral_comp_add_mul,smul_eq_mul]
  congr 1
  exact intervalIntegral.integral_congr fun x _ => by rw [abscissa_eq n w r x]

theorem coordinate (hs : StripEntropy S M) (hn : 256 ≤ n) (hw : w ∈ Ioc (0:ℝ) 1)
    (hnw : 1000 ≤ (n:ℝ)*w) (hN : 0 < N) (hr : r ∈ Icc N (2*N)) :
    w*N*(mean S n w r / r) ≤ ∫ X in strip n w N, raw S n r X / r := by
  have hp := hN.trans_le hr.1
  have ha : 1/16 ∈ labels := by norm_num [Leakage.labels]
  have hb : 1/12 ∈ labels := by norm_num [Leakage.labels]
  have hu := Icc_subset_Icc (abscissa_strip hn hw.1 hnw hN hr ha).1
    (abscissa_strip hn hw.1 hnw hN hr hb).2
  have he := setIntegral_mono_set (raw_integrable hs hn w N r)
    ((ae_restrict_mem (show MeasurableSet (strip n w N) from measurableSet_Icc)).mono
      fun _ hx => raw_nonneg hs hn (extent_nonneg hn hr (strip_sub hw.2 hN hx)))
    (Eventually.of_forall fun _ h => hu h)
  rw [← change_label S hn hw.1 hp] at he
  rw [integral_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right (speed_bound hn hw.1 hN hr)
    (mean_nonneg hs hn hw.1 hnw hp)).trans he) hp.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Crown
end
