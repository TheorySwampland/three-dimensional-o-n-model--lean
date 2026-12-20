module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Approximation
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Domination
import Mathlib.Topology.Order.IsLUB

/-! Removal of an almost everywhere positive factor. All truncations use
the same finite window as the factor and the observable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open Filter MeasureTheory ProbabilityTheory
open StatisticalMechanics (shift)
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 IsReflectionPositiveState)

variable {N : ℕ+} {μ : Measure (SpinConfiguration N)} [IsProbabilityMeasure μ]
  {T C V : SpinConfiguration N → ℝ} {r s : ℕ} {ε : ℝ}

def clip (T C : SpinConfiguration N → ℝ) (ε : ℝ) : SpinConfiguration N → ℝ :=
  fun σ => min (1 : ℝ) (T σ / ε) * C σ

omit [IsProbabilityMeasure μ] in
theorem abs_clip_le (ht : ∀ᵐ σ ∂μ, 0 < T σ) (hb : ∀ σ, |C σ| ≤ 1) (hε : 0 < ε) :
    ∀ᵐ σ ∂μ, |clip T C ε σ| ≤ 1 := by
  filter_upwards [ht] with σ hσ
  rw [clip, abs_mul, abs_of_nonneg (le_min zero_le_one (div_nonneg hσ.le hε.le))]
  exact (mul_le_of_le_one_left (abs_nonneg _) (min_le_left _ _)).trans (hb σ)

theorem isLocalL2_clip (hT : IsLocalL2 μ (Metric.closedBall 0 r) T)
    (hC : IsLocalL2 μ (Metric.closedBall 0 r) C)
    (ht : ∀ᵐ σ ∂μ, 0 < T σ) (hb : ∀ σ, |C σ| ≤ 1) (hε : 0 < ε) :
    IsLocalL2 μ (Metric.closedBall 0 r) (clip T C ε) := by
  have hm : Measurable (clip T C ε) :=
    (measurable_const.min (hT.measurable.div_const ε)).mul hC.measurable
  refine ⟨hm, memLp_of_bounded (a := -1) (b := 1) ?_ hm.aestronglyMeasurable 2, ?_⟩
  · exact (abs_clip_le ht hb hε).mono fun _ h => abs_le.mp h
  · intro σ τ h
    simp only [clip, hT.dependsOn h, hC.dependsOn h]

/-- For almost every configuration the truncated observable is eventually
equal to the original one along any positive sequence decreasing to zero. -/
theorem ZeroCross.of_clip (hr : IsReflectionPositiveState μ)
    (hT : IsLocalL2 μ (Metric.closedBall 0 r) T) (hC : IsLocalL2 μ (Metric.closedBall 0 r) C)
    (hV : IsLocalL2 μ (Metric.closedBall 0 s) V)
    (ht : ∀ᵐ σ ∂μ, 0 < T σ) (hb : ∀ σ, |C σ| ≤ 1)
    (hz : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ZeroCross μ (clip T C ε) V) :
    ZeroCross μ C V := by
  obtain ⟨u, _, hu, hlim⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one : (0 : ℝ) < 1)
  refine ZeroCross.of_bounded_ae (U' := fun n => clip T C (u n)) hr hC hV
    (fun n => isLocalL2_clip hT hC ht hb (hu n).1) (fun n => hz _ (hu n)) 1
    (fun n => abs_clip_le ht hb (hu n).1) ?_
  filter_upwards [ht] with σ hσ
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hlim.eventually (gt_mem_nhds hσ)] with n hn
  have he := (one_le_div (hu n).1).mpr hn.le
  simp only [clip, min_eq_left he, one_mul]

theorem zeroCross_of_clip_domination (hr : IsReflectionPositiveState μ)
    (hT : IsLocalL2 μ (Metric.closedBall 0 r) T) (hC : IsLocalL2 μ (Metric.closedBall 0 r) C)
    (hV : IsLocalL2 μ (Metric.closedBall 0 s) V)
    (ht : ∀ᵐ σ ∂μ, 0 < T σ) (hb : ∀ σ, |C σ| ≤ 1)
    (hdom : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ x y : Site,
      0 ≤ covariance (clip T C ε ∘ shift x) (V ∘ shift y) μ ∧
      ε * covariance (clip T C ε ∘ shift x) (V ∘ shift y) μ ≤
        covariance ((T * C) ∘ shift x) (V ∘ shift y) μ)
    (hz : ZeroCross μ (T * C) V) : ZeroCross μ C V := by
  have hm : MemLp (T * C) 2 μ := by
    refine hT.memLp.of_le (hT.measurable.mul hC.measurable).aestronglyMeasurable
      (Eventually.of_forall fun σ => ?_)
    simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hb σ)
  refine ZeroCross.of_clip hr hT hC hV ht hb fun ε hε => ?_
  refine hz.of_domination_offDiagonal hr hm (isLocalL2_clip hT hC ht hb hε.1).memLp hV.memLp
    (C := ε⁻¹) fun x y _ => ?_
  obtain ⟨h0, h1⟩ := hdom ε hε x y
  rw [abs_of_nonneg h0, inv_mul_eq_div, le_div_iff₀ hε.1, mul_comm]
  exact h1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
