module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Volume.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.WindowCovariance

/-! Pass to the limit in the averaged displacement pairing, including displacements that stay in the same cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic

open Filter MeasureTheory QFTInfra.Foundation Spatial
open Critical (Spacing RealTest windowPair componentTest)
open OrderedPhase (samplePoint)
open OrderedPhase.Rotation (averaged gridAverage)
open Volume (density mass)
open scoped Topology
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ : FieldLaw 2}
    {F : Spacing → SpinConfiguration 2 → Field 2}
    {v : ℕ → ℕ} {η : ℝ} {i : ℕ} {f g : RealTest}

open Volume (major)
open OrderedPhase.Rotation (exists_gridAverage_bound tendsto_gridAverage measurable_gridAverage)

theorem scales (hv : Tendsto v atTop atTop) : Tendsto (Volume.scale ∘ v) atTop atTop :=
  tendsto_Ioi_atTop.mpr ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp hv)

theorem measurable_density (ν : ProbabilityMeasure (SpinConfiguration 2)) (i : ℕ) :
    Measurable (density ν i) := by
  exact ((measurable_of_countable (twoPoint ν)).comp
    (OrderedPhase.Rotation.measurable_index (Volume.scale i))).div_const _

def form (G : Point 2 → ℝ) (f g : RealTest) := ∫ Z, G Z * averaged f g Z

def discrete (ν : ProbabilityMeasure (SpinConfiguration 2)) (i : ℕ)
    (f g : RealTest) :=
  ∫ Z, density ν i Z * gridAverage (Volume.scale i) f g Z

theorem discrete_limit (h : Limit.Joint ν η atTop v) (hη : 0 ≤ η)
    (hf : HasCompactSupport (⇑f)) (hg : HasCompactSupport (⇑g)) :
    Tendsto (fun n => discrete ν (v n) f g) atTop
      (𝓝 (form (Pair.profile ν atTop v .magnetic) f g)) := by
  obtain ⟨C,hC,he⟩ := Volume.dominates h hη
  obtain ⟨L,M,_,hM,hb⟩ := exists_gridAverage_bound f g hf hg
  let B := (Metric.ball 0 (L+1)).indicator (major C)
  have hi : Integrable B := (Volume.integrable_major C _).integrable_indicator measurableSet_ball
  refine tendsto_integral_filter_of_dominated_convergence (fun Z => B Z * M)
    (.of_forall fun _ => ((measurable_density _ _).mul (measurable_gridAverage _ _ _)).aestronglyMeasurable)
    ?_ (hi.mul_const M) ?_
  · filter_upwards [he] with n hn
    filter_upwards [Volume.off] with Z hz
    have ht := hb (Volume.scale (v n)) (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))) Z
    rw [norm_mul,Real.norm_eq_abs]
    by_cases hu : Z ∈ Metric.ball (0 : Point 2) (L+1)
    · rw [show B Z = major C Z from Set.indicator_of_mem hu _]
      exact mul_le_mul (hn Z hz) ht.1 (norm_nonneg _) (by unfold major; positivity)
    have hl : L < ‖Z‖ := by rw [Metric.mem_ball,dist_zero_right] at hu; linarith
    rw [ht.2 hl,norm_zero,mul_zero,show B Z = 0 from Set.indicator_of_notMem hu _,zero_mul]
  filter_upwards [Volume.off] with Z hz
  exact (Volume.approx h hz).mul (tendsto_gridAverage (scales h.grows) f g hf hg Z)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic
end
