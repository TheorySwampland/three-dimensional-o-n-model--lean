module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full.Result
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! The two measures agree on the open ball of radius seven. Windows increase to every bounded nonnegative test function on this ball. The required depth of the intact region depends only on the free state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full

open MeasureTheory Filter
open Bridge Threshold State Long.Cone.Flow
open Bridge.Prediction (Shrink)
open Harmonic (Limit.Joint)
open Height.Wave (Space)
open scoped Topology ENNReal NNReal BoundedContinuousFunction
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η α : ℝ} {v : ℕ → ℕ} {M : ℕ}
  {𝒰 : Filter ℕ} {S : ℕ → Arrival} {h₀ k : Measure Space} {f : Space → ℝ}

/-- An increasing sequence of cutoffs on the ball of radius r. -/
def cutoff (r : ℝ) (n : ℕ) (x : Space) : ℝ := min 1 (n * tent r x)

theorem cutoff_window (r : ℝ) (n : ℕ) : Window (cutoff r n) r :=
  ⟨by unfold cutoff; have := (tent_window r).continuous; fun_prop,
    fun x => le_min zero_le_one (mul_nonneg (Nat.cast_nonneg n) ((tent_window r).nonneg x)),
    fun x hx => by rw [cutoff,(tent_window r).outside x hx,mul_zero,min_eq_right zero_le_one]⟩

theorem cutoff_limit (r : ℝ) (x : Space) :
    Tendsto (fun n => cutoff r n x) atTop (𝓝 ((Metric.ball (0:Space) r).indicator 1 x)) := by
  by_cases hx : x ∈ Metric.ball (0:Space) r
  · rw [Set.indicator_of_mem hx]
    have ht := tent_pos (mem_ball_zero_iff.mp hx)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (tent r x)⁻¹] with n hn
    rw [cutoff,min_eq_left ((inv_le_iff_one_le_mul₀ ht).mp hn)]
    rfl
  · rw [Set.indicator_of_notMem hx]
    refine tendsto_const_nhds.congr fun n => ?_
    rw [mem_ball_zero_iff,not_lt] at hx
    rw [cutoff,show tent r x = 0 from max_eq_left (by linarith),mul_zero,min_eq_right zero_le_one]

/-- Two finite measures with the same windows agree on the open ball. -/
theorem windows_eq {μ ρ : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ρ] {r : ℝ}
    (h : ∀ f : Space → ℝ, Window f r → ∫ x, f x ∂μ = ∫ x, f x ∂ρ) :
    μ.restrict (Metric.ball 0 r) = ρ.restrict (Metric.ball 0 r) := by
  have hl (μ : Measure Space) [IsFiniteMeasure μ] (f : Space →ᵇ ℝ≥0) :
      Tendsto (fun n => ∫ x, (f x:ℝ) * cutoff r n x ∂μ) atTop
        (𝓝 (∫ x in Metric.ball 0 r, (f x:ℝ) ∂μ)) := by
    rw [← integral_indicator measurableSet_ball]
    refine tendsto_integral_of_dominated_convergence (fun _ => (nndist f 0:ℝ)) (fun n => ?_)
      (integrable_const _)
      (fun n => .of_forall fun x => ?_) (.of_forall fun x => ?_)
    · exact ((NNReal.continuous_coe.comp f.continuous).mul (cutoff_window r n).continuous).aestronglyMeasurable
    · rw [norm_mul,Real.norm_of_nonneg (NNReal.coe_nonneg _),Real.norm_of_nonneg ((cutoff_window r n).nonneg x)]
      refine (mul_le_of_le_one_right (NNReal.coe_nonneg _) (min_le_left ..)).trans ?_
      exact NNReal.coe_le_coe.mpr (BoundedContinuousFunction.NNReal.upper_bound f x)
    · have ht := (cutoff_limit r x).const_mul (f x:ℝ)
      refine ht.trans_eq (congrArg 𝓝 ?_)
      by_cases hx : x ∈ Metric.ball (0:Space) r
      · rw [Set.indicator_of_mem hx,Set.indicator_of_mem hx,Pi.one_apply,mul_one]
      · rw [Set.indicator_of_notMem hx,Set.indicator_of_notMem hx,mul_zero]
  refine ext_of_forall_lintegral_eq_of_IsFiniteMeasure fun f => ?_
  have hi (μ : Measure Space) [IsFiniteMeasure μ] : Integrable (fun x => (f x:ℝ)) μ :=
    Integrable.of_bound (NNReal.continuous_coe.comp f.continuous).aestronglyMeasurable (nndist f 0:ℝ)
      (.of_forall fun x => by
        rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
        exact NNReal.coe_le_coe.mpr (BoundedContinuousFunction.NNReal.upper_bound f x))
  rw [lintegral_coe_eq_integral _ (hi _),lintegral_coe_eq_integral _ (hi _)]
  refine congrArg ENNReal.ofReal (tendsto_nhds_unique (hl μ f) ((hl ρ f).congr fun n => ?_))
  have hw := cutoff_window r n
  exact (h _ ⟨(NNReal.continuous_coe.comp f.continuous).mul hw.continuous,
    fun x => mul_nonneg (NNReal.coe_nonneg _) (hw.nonneg x),
    fun x hx => by
      change (f x:ℝ) * cutoff r n x = 0
      rw [hw.outside x hx,mul_zero]⟩).symm

/-- For a fixed depth of the intact region, the law of the terminal vertex and the measure of the
first mark agree on the open ball of radius seven. -/
theorem full (hν : IsFreeBoundaryState betaChi ν) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ η : ℝ, 0 < η → η < 1/8 → ∀ v : ℕ → ℕ, Limit.Joint ν η atTop v → ∀ 𝒰 : Filter ℕ, 𝒰.NeBot → 𝒰 ≤ atTop →
      ∀ S : ℕ → Arrival, (∀ i, (S i).Ready M (v i)) → ∀ α : ℝ, 0 < α → ∀ h₀ k : Measure Space,
        Ended ν v 𝒰 S h₀ → Carried ν v 𝒰 S (potential α (green ν v)) k →
        Free ν v 𝒰 (potential α (green ν v)) α → Inner ν v 𝒰 S (potential α (green ν v)) α →
          k.restrict (Metric.ball 0 7) = h₀.restrict (Metric.ball 0 7) ∧
            ∀ f : Space → ℝ, Window f 7 → ∫ x, f x ∂k = ∫ x, f x ∂h₀ := by
  obtain ⟨B,hB⟩ := Bridge.Prediction.shrink hν
  refine ⟨B*16,fun M hM η hη hη' v h 𝒰 _ h𝒰 S hS α hα h₀ k hE hC hF hI => ?_⟩
  have := hC.1
  have hh₁ : h₀ Set.univ ≤ 1 := hE.1
  have : IsFiniteMeasure h₀ := ⟨hh₁.trans_lt ENNReal.one_lt_top⟩
  have hi (f : Space → ℝ) (hf : Window f 7) := identify h hη hη' hα hB hM h𝒰 hS hE hC hF hI hf
  exact ⟨windows_eq hi,hi⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full
end
