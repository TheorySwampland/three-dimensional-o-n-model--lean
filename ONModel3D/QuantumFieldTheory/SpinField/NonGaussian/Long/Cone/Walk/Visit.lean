module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Walk.Step

/-! Visits and exits of the walk. The potential of a ball bounds the visits to it. Seen from the starting point, the same potential controls the landing positions after an exit, in proportion to the mean number of steps. A constant killing is at most the inverse of every ball mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Walk

open MeasureTheory Set Metric
open scoped ENNReal

variable {U k : Space → ℝ≥0∞} {c : ℝ≥0∞} {S T : Set Space} {f g : Space → ℝ≥0∞} {x z : Space}
  {s t : ℝ}

theorem average_one (_hk : Measurable k) (hS : MeasurableSet S) (x : Space) :
    average k (S.indicator fun _ => 1) x = ∫⁻ y in S, k (y-x) := by
  rw [← lintegral_indicator hS]
  refine lintegral_congr fun y => ?_
  by_cases h : y ∈ S
  · simp only [indicator_of_mem h,mul_one]
  · simp only [indicator_of_notMem h,mul_zero]

theorem occupy_next (hk : Measurable k) (hS : MeasurableSet S) (n : ℕ) :
    (∫⁻ y, average k (S.indicator fun _ => 1) y ∂occupy k S x n) = occupy k S x (n+1) univ := by
  rw [← occupy_succ hk hS measurable_const,lintegral_one]

theorem Step.potential (h : Step U k c) (t : ℝ) (z : Space) :
    average k (fun y => c * seen U t y) z + average k ((ball 0 t).indicator fun _ => 1) z =
      c * seen U t z := by
  rw [average_one h.measurable measurableSet_ball,h.renew t z,add_comm]
  rfl

theorem indicator_le (S : Set Space) (f : Space → ℝ≥0∞) (y : Space) : S.indicator f y ≤ f y :=
  indicator_le_self' (fun _ _ => zero_le) y

/-- The visits after time `a` to a set inside a ball. -/
theorem Step.visits (h : Step U k c) (hU : Decreasing U) (hS : MeasurableSet S)
    (hs : S ⊆ ball 0 t) (a : ℕ) :
    (∑' i, occupy k S x (a+i+1) univ) ≤ c * mass U t * occupy k S x a univ := by
  have hg : Measurable fun y => c * seen U t y := (measurable_seen hU.measurable t).const_mul c
  have hm := measurable_average h.measurable
    ((measurable_const (a := (1:ℝ≥0∞))).indicator hS)
  refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
  have hr := reward (r := 0) h.measurable hS hg hm (x := x) (fun z => ?_) a n
  · simp only [occupy_next h.measurable hS,zero_mul,add_zero] at hr
    refine (le_self_add.trans hr).trans ?_
    rw [← lintegral_const]
    exact lintegral_mono fun y => mul_le_mul_right (hU.seen_le t y) c
  · rw [add_zero,← h.potential t z]
    refine add_le_add (average_mono (indicator_le S _) z) (average_mono (fun y => ?_) z)
    exact indicator_le_indicator_of_subset hs (fun _ => zero_le) y

theorem Step.free_visits (h : Step U k c) (hU : Decreasing U) (n : ℕ) :
    (∑ i ∈ Finset.range n, occupy k univ x (i+1) (ball 0 t)) ≤ c * mass U t := by
  have hg : Measurable fun y => c * seen U t y := (measurable_seen hU.measurable t).const_mul c
  have hb : Measurable ((ball (0:Space) t).indicator fun _ => (1:ℝ≥0∞)) :=
    measurable_const.indicator measurableSet_ball
  have hr := reward (r := 0) h.measurable .univ hg (measurable_average h.measurable hb) (x := x)
    (fun z => by rw [indicator_univ,add_zero,h.potential t z]) 0 n
  simp only [zero_mul,add_zero,zero_add] at hr
  have he (i : ℕ) : (∫⁻ y, average k ((ball (0:Space) t).indicator fun _ => 1) y
      ∂occupy k univ x i) = occupy k univ x (i+1) (ball 0 t) := by
    have hh := occupy_succ h.measurable .univ hb (x := x) i
    rw [indicator_univ] at hh
    rw [← hh,lintegral_indicator_const measurableSet_ball,one_mul]
  simp only [he] at hr
  refine (le_self_add.trans hr).trans ?_
  rw [occupy_zero hg]
  exact mul_le_mul_right (hU.seen_le t x) c

theorem Step.killing (h : Step U k c) (hU : Decreasing U) (hc : c ≠ ∞) (t : ℝ) :
    (1 - ∫⁻ y, k y) * (c * mass U t) ≤ 1 := by
  have hf : c * mass U t ≠ ∞ := ENNReal.mul_ne_top hc (hU.finite t)
  have hk := ne_top_of_le_ne_top ENNReal.one_ne_top h.total
  have he := h.renew t 0
  rw [seen_zero] at he
  have hu : c * mass U t ≤ 1 + (∫⁻ y, k y) * (c * mass U t) := by
    refine he.le.trans (add_le_add ?_ ?_)
    · refine (setLIntegral_le_lintegral _ _).trans ?_
      simpa only [sub_zero] using h.total
    · rw [← average_const h.measurable (c * mass U t) 0]
      exact average_mono (fun y => mul_le_mul_right (hU.seen_le t y) c) 0
  refine ENNReal.le_of_add_le_add_right (ENNReal.mul_ne_top hk hf) ?_
  rwa [← add_mul,tsub_add_cancel_of_le h.total,one_mul]

/-- The loss of potential from the starting point `x`. -/
def gap (U : Space → ℝ≥0∞) (c : ℝ≥0∞) (s : ℝ) (x y : Space) : ℝ≥0∞ :=
  c * (mass U s - seen U s (y-x))

theorem measurable_gap (hU : Measurable U) (c : ℝ≥0∞) (s : ℝ) (x : Space) :
    Measurable (gap U c s x) :=
  (measurable_const.sub ((measurable_seen hU s).comp (measurable_id.sub_const x))).const_mul c

theorem gap_add (hU : Decreasing U) (y : Space) :
    gap U c s x y + c * seen U s (y-x) = c * mass U s := by
  rw [gap,← mul_add,tsub_add_cancel_of_le (hU.seen_le s _)]

theorem Step.gap_le (h : Step U k c) (hU : Decreasing U) (hc : c ≠ ∞) (z : Space) :
    average k (gap U c s x) z ≤ gap U c s x z + 1 := by
  have hf : c * seen U s (z-x) ≠ ∞ :=
    ENNReal.mul_ne_top hc (ne_top_of_le_ne_top (hU.finite s) (hU.seen_le s _))
  refine ENNReal.le_of_add_le_add_right hf ?_
  have hs : average k (fun y => c * seen U s (y-x)) z = average k (fun y => c * seen U s y) (z-x) := by
    rw [average_shift,average_shift]
    simp only [add_sub_assoc]
  have hu : average k (gap U c s x) z + average k (fun y => c * seen U s (y-x)) z ≤ c * mass U s := by
    rw [← average_add h.measurable (measurable_gap hU.measurable c s x)]
    simp only [gap_add hU]
    rw [average_const h.measurable]
    exact mul_le_of_le_one_left' h.total
  have ho : average k ((ball (0:Space) s).indicator fun _ => 1) (z-x) ≤ 1 := by
    refine (average_mono (indicator_le _ _) _).trans ?_
    rw [average_const h.measurable,mul_one]
    exact h.total
  rw [add_right_comm,gap_add hU]
  refine le_trans ?_ (add_le_add hu ho)
  rw [hs,add_assoc,h.potential s (z-x)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Walk
end
