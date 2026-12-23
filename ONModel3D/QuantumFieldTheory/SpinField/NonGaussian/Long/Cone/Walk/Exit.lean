module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Walk.Visit
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! The law of the first position in `T` for a walk which has stayed in `S`. Its tail is controlled by the mean number of steps and the potential seen from the start. A bounded function satisfying the one-step inequality is bounded by the killing before the exit and the mean of a second function there. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Walk

open MeasureTheory Set Metric Filter
open scoped ENNReal Topology

variable {U k : Space → ℝ≥0∞} {c : ℝ≥0∞} {S T : Set Space} {f F G : Space → ℝ≥0∞} {x z : Space}
  {s t : ℝ}

/-- The mean number of positions before the exit, including the start. -/
def stay (k : Space → ℝ≥0∞) (S : Set Space) (x : Space) : ℝ≥0∞ := ∑' n, occupy k S x n univ

def leave (k : Space → ℝ≥0∞) (S T : Set Space) (x : Space) : Measure Space :=
  Measure.sum fun n => next k T (occupy k S x n)

theorem lintegral_leave (hk : Measurable k) (hT : MeasurableSet T) (hf : Measurable f) :
    (∫⁻ y, f y ∂leave k S T x) = ∑' n, ∫⁻ y, average k (T.indicator f) y ∂occupy k S x n := by
  rw [leave,lintegral_sum_measure]
  exact tsum_congr fun n => lintegral_next hk hT _ hf

theorem leave_ae (hT : MeasurableSet T) : ∀ᵐ y ∂leave k S T x, y ∈ T := by
  have hh := (Measure.ae_sum_iff' (p := fun y => y ∈ T)
    (μ := fun n => next k T (occupy k S x n)) hT).mpr fun n => ae_restrict_mem hT
  exact hh

theorem split_average (hk : Measurable k) (hS : MeasurableSet S) (hf : Measurable f)
    (hd : Disjoint S T) (z : Space) :
    average k (S.indicator f) z + average k (T.indicator f) z = average k ((S ∪ T).indicator f) z := by
  rw [← average_add hk (hf.indicator hS),indicator_union_of_disjoint hd]

theorem Step.landing (h : Step U k c) (hU : Decreasing U) (hc : c ≠ ∞) (hS : MeasurableSet S)
    (hT : MeasurableSet T) (hd : Disjoint S T) (hs : 0 < s) (x : Space) :
    c * mass U s * leave k S T x {y | 3*s ≤ ‖y-x‖} ≤ 2 * stay k S x := by
  have hg := measurable_gap hU.measurable c s x
  have hm := measurable_average h.measurable (hg.indicator hT)
  have hl : (∫⁻ y, gap U c s x y ∂leave k S T x) ≤ stay k S x := by
    rw [lintegral_leave h.measurable hT hg]
    refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
    have hr := reward (r := 1) h.measurable hS hg hm (x := x) (fun z => ?_) 0 n
    · rw [occupy_zero hg,gap,sub_self,seen_zero,tsub_self,mul_zero,zero_add,one_mul] at hr
      simp only [zero_add] at hr
      exact (le_self_add.trans hr).trans (sum_le_tsum _)
    · rw [split_average h.measurable hS hg hd]
      exact (average_mono (indicator_le _ _) z).trans (h.gap_le hU hc z)
  have hset : MeasurableSet {y : Space | 3*s ≤ ‖y-x‖} :=
    measurableSet_le measurable_const (measurable_id.sub_const x).norm
  rw [← setLIntegral_const]
  calc
    _ ≤ ∫⁻ y in {y | 3*s ≤ ‖y-x‖}, 2 * gap U c s x y ∂leave k S T x := by
      refine setLIntegral_mono (hg.const_mul 2) fun y hy => ?_
      have hf : 2 * (c * seen U s (y-x)) ≠ ∞ := ENNReal.mul_ne_top (by norm_num)
        (ENNReal.mul_ne_top hc (ne_top_of_le_ne_top (hU.finite s) (hU.seen_le s _)))
      refine ENNReal.le_of_add_le_add_right hf ?_
      rw [← mul_add,gap_add hU,two_mul (c * mass U s),mul_left_comm]
      exact add_le_add le_rfl (mul_le_mul_right (hU.seen_half hs hy) c)
    _ ≤ ∫⁻ y, 2 * gap U c s x y ∂leave k S T x := setLIntegral_le_lintegral _ _
    _ = 2 * ∫⁻ y, gap U c s x y ∂leave k S T x := lintegral_const_mul _ hg
    _ ≤ _ := mul_le_mul_right hl 2

theorem occupy_vanish (h : stay k S x ≠ ∞) :
    Tendsto (fun n => occupy k S x n univ) atTop (𝓝 0) := ENNReal.tendsto_atTop_zero_of_tsum_ne_top h

/-- Iterate the one-step inequality until the exit. -/
theorem leave_bound (hk : Measurable k) (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hF : Measurable F) (hF' : ∀ y, F y ≤ 1) (hG : Measurable G) {r : ℝ≥0∞}
    (h : ∀ z, F z ≤ r + average k (T.indicator G) z + average k (S.indicator F) z)
    (hs : stay k S x ≠ ∞) : F x ≤ r * stay k S x + ∫⁻ y, G y ∂leave k S T x := by
  have hm := measurable_average hk (hG.indicator hT)
  have hh (n : ℕ) : F x ≤ (r * ∑ i ∈ Finset.range n, occupy k S x i univ) +
      (∑ i ∈ Finset.range n, ∫⁻ y, average k (T.indicator G) y ∂occupy k S x i) +
        ∫⁻ y, F y ∂occupy k S x n := by
    induction n with
    | zero => simp [occupy_zero hF]
    | succ n ih =>
      refine ih.trans ?_
      have hu := lintegral_mono (μ := occupy k S x n) h
      have hm' : Measurable fun z => r + average k (T.indicator G) z := measurable_const.add hm
      rw [lintegral_add_left hm',lintegral_add_left measurable_const,
        lintegral_const,← occupy_succ hk hS hF] at hu
      rw [Finset.sum_range_succ,Finset.sum_range_succ,mul_add]
      refine (add_le_add le_rfl hu).trans_eq ?_
      ac_rfl
  have ht : Tendsto (fun n => r * stay k S x + (∫⁻ y, G y ∂leave k S T x) + occupy k S x n univ)
      atTop (𝓝 (r * stay k S x + (∫⁻ y, G y ∂leave k S T x) + 0)) :=
    tendsto_const_nhds.add (occupy_vanish hs)
  rw [← add_zero (r * _ + _)]
  refine ge_of_tendsto' ht fun n => (hh n).trans ?_
  refine add_le_add (add_le_add (mul_le_mul_right (sum_le_tsum _) r) ?_) ?_
  · rw [lintegral_leave hk hT hG]
    exact sum_le_tsum _
  · rw [← lintegral_one]
    exact lintegral_mono hF'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Walk
end
