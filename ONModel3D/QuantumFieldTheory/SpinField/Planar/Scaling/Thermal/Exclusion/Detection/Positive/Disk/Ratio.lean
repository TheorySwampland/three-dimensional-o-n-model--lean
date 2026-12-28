module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Borel

/-! Use a bounded measurable ratio of two observed-plane states and
discard only the event where the denominator is too small. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Split

open Cross.Plane (State value measured agrees)
open CenterPlane (observed observed_le)

def bad (v w : State) (B : ℝ) :=
  {σ | B * |value w σ| < |value v σ|}

theorem bad_measured (v w : State) (B : ℝ) :
    MeasurableSet[observed 2 (plane 0)] (bad v w B) := by
  let : MeasurableSpace (SpinConfiguration 2) := observed 2 (plane 0)
  exact measurableSet_lt (measurable_const.mul (measured w).abs) (measured v).abs

def ratio (v w : State) (B : ℝ) (σ : SpinConfiguration 2) :=
  if σ ∈ bad v w B then 0 else value v σ / value w σ

theorem ratio_measured (v w : State) (B : ℝ) :
    Measurable[observed 2 (plane 0)] (ratio v w B) := by
  let : MeasurableSpace (SpinConfiguration 2) := observed 2 (plane 0)
  exact Measurable.ite (bad_measured v w B) measurable_const ((measured v).div (measured w))

theorem ratio_le (v w : State) {B : ℝ} (hb : 0 ≤ B) (σ : SpinConfiguration 2) :
    |ratio v w B σ| ≤ B := by
  unfold ratio
  split
  · rwa [abs_zero]
  rename_i he
  by_cases hw : value w σ = 0
  · simp [hw,hb]
  rw [abs_div,div_le_iff₀ (abs_pos.mpr hw)]
  exact le_of_not_gt he

theorem ratio_error (v w : State) (B : ℝ) :
    (∫ σ, (value v σ - ratio v w B σ * value w σ)^2 ∂vacuum) =
      Domination.mass (Cross.Plane.embed v) (bad v w B) := by
  have hm : MeasurableSet (bad v w B) := (bad_measured v w B).1
  rw [Domination.mass,← integral_indicator hm]
  refine integral_congr_ae ?_
  filter_upwards [agrees v] with σ hσ
  by_cases he : σ ∈ bad v w B
  · rw [Set.indicator_of_mem he,hσ,Real.norm_eq_abs,sq_abs]
    simp [ratio,he]
  rw [Set.indicator_of_notMem he,ratio,ite_eq_right he]
  by_cases hw : value w σ = 0
  · have hu : |value v σ| ≤ B * |value w σ| := le_of_not_gt he
    rw [hw,abs_zero,mul_zero] at hu
    simp [abs_nonpos_iff.mp hu]
  rw [div_mul_cancel₀ _ hw,sub_self,zero_pow (by decide : 2 ≠ 0)]

end Split

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
