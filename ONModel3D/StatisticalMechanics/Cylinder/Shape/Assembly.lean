module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Window
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Matched
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Ordinary
import Mathlib.Tactic

/-! Passing from the susceptibility estimate to both the ordinary heat trace and the mean-square vacuum radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation
  (fieldLaw fieldFactor total)
open FixedCenter.Large (prismMap)

variable {N L : ℕ+} {β ρ m : ℝ} {r : ℕ} [NeZero r]

variable {a b : ℕ+ → ℝ}

theorem Window.limit (h : Window N β ρ m r a b) :
    Tendsto (fun L => defect N L β ρ m r (a L)) widths (𝓝 0) := by
  have h₁ := h.high.limit h.far
  have h₂ := h.twice.limit (h.far.const_mul_atTop zero_lt_two)
  have ha := tendsto_nhdsWithin_iff.mp h.small
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hd : 0 < ε / 6 := by positivity
  filter_upwards [ha.1.eventually_lt_const zero_lt_one, ha.2,
    h.far.eventually_gt_atTop 1, Metric.tendsto_nhds.mp h₁ _ hd, Metric.tendsto_nhds.mp h₂ _ hd,
    h.error hd] with L h₃ h₄ h₅ h₆ h₇ h₈
  have hp : 0 < a L := h₄
  have hb := backward hp (h₃.trans h₅)
    (fun t ht => defect_deriv N L β ρ m r (hp.trans_le ht.1))
    (fun t ht => speed_deriv N L β ρ m r (hp.trans_le ht.1)) h₈
  simp only [Real.dist_eq, sub_zero] at h₆ h₇ ⊢
  linarith only [hb,h₆,h₇,he]

theorem Window.matched (h : Window N β ρ m r a b) : Matched N β ρ m r :=
  ⟨a,h.small,h.large,h.endpoint,h.cube,h.limit⟩

omit [NeZero r] in
theorem Relative.of_window (hρ : 0 < ρ) (hm : 0 < m)
    (h : ∀ r : ℕ, ∀ [NeZero r], ∃ a b, Window N β ρ m r a b) : Relative N β ρ := by
  refine Relative.of_matched hρ hm ?_
  intro r _
  obtain ⟨a,b,hw⟩ := h r
  exact hw.matched

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
