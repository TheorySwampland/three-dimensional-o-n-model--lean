module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State.Plateau
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Mark.Clock

/-! The law of the actual clock on the bridges of a single arrival state. Its moments are the lattice readings in the state limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State

open MeasureTheory Filter
open Bridge Threshold
open Height.Wave (Space)
open scoped Topology ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : Arrival} {M v j : ℕ}
  {f w : Space → ℝ} {b : ↥S.box} {r : ↥S.box → ℝ}

namespace Arrival

theorem clock_nonneg (hν : IsFreeBoundaryState betaChi ν) (hw : ∀ x, 0 ≤ w x) (hr : r ≤ 1)
    (b : ↥S.box) : 0 ≤ S.clock ν v w b r :=
  div_nonneg (Finset.sum_nonneg fun y _ => mul_nonneg (hw _) (sub_nonneg.mpr (hr y)))
    (mul_nonneg (by positivity) (Qualification.amplitude_pos hν _).le)

theorem clock_le (hν : IsFreeBoundaryState betaChi ν) (hw : ∀ x, 0 ≤ w x) (hr : 0 ≤ r)
    (b : ↥S.box) : S.clock ν v w b r ≤ S.clock ν v w b 0 := by
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left ?_ (hw _))
    (mul_nonneg (by positivity) (Qualification.amplitude_pos hν _).le)
  exact sub_le_sub_left (hr y) 1

theorem measurable_clock (S : Arrival) (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ)
    (w : Space → ℝ) (b : ↥S.box) :
    Measurable fun t : History ↥S.box => S.clock ν v w b (t 0) := by
  unfold clock
  fun_prop

theorem Ready.bound (h : S.Ready M v) (b : ↥S.box) :
    ∀ᵐ t ∂Marked.law S.graph S.q S.a b, 0 ≤ t 0 ∧ t 0 ≤ 1 :=
  (Marked.law_bound _ _ _ h.intact.nonneg).mono fun _ ht => ⟨ht.1,ht.2.trans h.intact.upper⟩

/-- The normalized law, weighted by a window of terminal vertices. -/
def law (S : Arrival) (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ)
    (f w : Space → ℝ) : Measure ℝ :=
  ∑ b, ENNReal.ofReal (f (place v S.o b.val) / S.row v) •
    (Marked.law S.graph S.q S.a b).map fun t => S.clock ν v w b (t 0)

theorem Ready.law_finite (h : S.Ready M v) : IsFiniteMeasure (S.law ν v f w) := by
  have hf (b : ↥S.box) := Marked.law_finite S.graph S.a b h.intact.nonneg
  have hs (b : ↥S.box) : IsFiniteMeasure (ENNReal.ofReal (f (place v S.o b.val) / S.row v) •
      (Marked.law S.graph S.q S.a b).map fun t => S.clock ν v w b (t 0)) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  unfold law
  infer_instance

theorem Ready.law_support (h : S.Ready M v) (hν : IsFreeBoundaryState betaChi ν)
    (hw : ∀ x, 0 ≤ w x) : S.law ν v f w (Set.Iio 0) = 0 := by
  rw [law,sum_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [smul_apply,Measure.map_apply (measurable_clock S ν v w b) measurableSet_Iio,smul_eq_mul]
  have hs : (fun t : History ↥S.box => S.clock ν v w b (t 0)) ⁻¹' Set.Iio 0 ⊆
      {t | ¬(0 ≤ t 0 ∧ t 0 ≤ 1)} :=
    fun t ht hn => (not_le_of_gt ht) (clock_nonneg hν hw hn.2 b)
  exact mul_eq_zero_of_right _ (measure_mono_null hs (ae_iff.mp (h.bound b)))

theorem Ready.integrable_clock (h : S.Ready M v) (hν : IsFreeBoundaryState betaChi ν)
    (hw : ∀ x, 0 ≤ w x) {F : ℝ → ℝ} (hF : Continuous F) (b : ↥S.box) :
    Integrable (fun t : History ↥S.box => F (S.clock ν v w b (t 0)))
      (Marked.law S.graph S.q S.a b) := by
  have hf := Marked.law_finite S.graph S.a b h.intact.nonneg
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := S.clock ν v w b 0)).exists_bound_of_continuousOn
    hF.continuousOn
  refine Integrable.of_bound (hF.measurable.comp (measurable_clock S ν v w b)).aestronglyMeasurable
    C ((h.bound b).mono fun t ht => hC _ ⟨clock_nonneg hν hw ht.2 b,clock_le hν hw ht.1 b⟩)

theorem Ready.law_integral (h : S.Ready M v) (hν : IsFreeBoundaryState betaChi ν)
    (hf : ∀ x, 0 ≤ f x) (hw : ∀ x, 0 ≤ w x) {F : ℝ → ℝ} (hF : Continuous F) :
    Integrable F (S.law ν v f w) ∧ (∫ t, F t ∂S.law ν v f w) =
      (∑ b, f (place v S.o b.val) *
        ∫ t, F (S.clock ν v w b (t 0)) ∂Marked.law S.graph S.q S.a b) / S.row v := by
  have hi (b : ↥S.box) : Integrable F ((Marked.law S.graph S.q S.a b).map
      fun t => S.clock ν v w b (t 0)) :=
    (integrable_map_measure hF.aestronglyMeasurable (measurable_clock S ν v w b).aemeasurable).mpr
      (h.integrable_clock hν hw hF b)
  have hs (b : ↥S.box) := (hi b).smul_measure (c := ENNReal.ofReal (f (place v S.o b.val) / S.row v))
    ENNReal.ofReal_ne_top
  refine ⟨integrable_finsetSum_measure.mpr fun b _ => hs b,?_⟩
  rw [law,integral_finsetSum_measure fun b _ => hs b,Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_smul_measure,ENNReal.toReal_ofReal (div_nonneg (hf _) h.row_pos.le),smul_eq_mul,
    integral_map (measurable_clock S ν v w b).aemeasurable hF.aestronglyMeasurable]
  ring

theorem Ready.law_moment (h : S.Ready M v) (hν : IsFreeBoundaryState betaChi ν)
    (hf : ∀ x, 0 ≤ f x) (hw : ∀ x, 0 ≤ w x) (j : ℕ) :
    Integrable (fun t => t^j) (S.law ν v f w) ∧
      (∫ t, t^j ∂S.law ν v f w) = S.moment ν v f w j :=
  h.law_integral hν hf hw (continuous_pow j)

end Arrival

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State
end
