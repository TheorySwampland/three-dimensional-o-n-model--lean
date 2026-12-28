module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Slice
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Lattice

/-! An annulus cutoff is automatically compactly supported.
Uniform power estimates of positive order can therefore be integrated
against an arbitrary continuous cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology InnerProductSpace ContDiff

namespace Table

variable {α F : Point 2 → ℝ} {M p : ℝ}

theorem measurable_ringRegion : MeasurableSet ringRegion :=
  (isOpen_lt continuous_const Geometry.continuous_radius).measurableSet.inter
    (isOpen_lt Geometry.continuous_radius continuous_const).measurableSet

theorem ring_compact (hs : tsupport α ⊆ ringRegion) : HasCompactSupport α := by
  refine (isCompact_closedBall (0 : Point 2) (1/4)).of_isClosed_subset
    (isClosed_tsupport _) fun x hx => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (Collision.norm_le_radius x).trans (hs hx).2.le

private theorem ring_zero (hs : tsupport α ⊆ ringRegion) {x : Point 2}
    (hx : x ∉ ringRegion) : α x = 0 :=
  image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))

private theorem ring_control (hs : tsupport α ⊆ ringRegion)
    (h : ∀ x ∈ ringRegion, |F x| ≤ M) (x : Point 2) :
    ‖α x * F x‖ ≤ |α x| * M := by
  by_cases hx : x ∈ ringRegion
  · rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (h x hx) (abs_nonneg _)
  simp only [ring_zero hs hx, zero_mul, norm_zero, abs_zero, le_refl]

theorem ring_integrable (hα : Continuous α) (hs : tsupport α ⊆ ringRegion)
    (hf : Measurable (fun x : ringRegion => F x)) (h : ∀ x ∈ ringRegion, |F x| ≤ M) :
    Integrable (fun x => α x * F x) := by
  have hi := (hα.integrable_of_hasCompactSupport (μ := volume) (ring_compact hs)).abs
  refine (hi.mul_const M).mono' ?_ (.of_forall (ring_control hs h))
  apply Measurable.aestronglyMeasurable
  refine measurable_of_restrict_of_restrict_compl measurable_ringRegion
    ((hα.measurable.comp measurable_subtypeVal).mul hf) ?_
  have he : ringRegionᶜ.domRestrict (fun x => α x * F x) = (fun _ => 0) :=
    funext fun x => by dsimp; rw [ring_zero hs x.property, zero_mul]
  rw [he]
  exact measurable_const

theorem ring_limit {U : Spacing → Point 2 → ℝ} (hp : 9 < p) (hα : Continuous α)
    (hs : tsupport α ⊆ ringRegion)
    (h : ∀ {r : Spacing}, r.val ≤ 1/32 → ∀ x ∈ ringRegion, |U r x| ≤ r.val ^ (p-9) * M) :
    Tendsto (fun r => ∫ x, α x * U r x) atBot (𝓝 0) := by
  have he : 0 < p-9 := sub_pos.mpr hp
  have ht := tendsto_spacing_zero.rpow_const (p := p-9) (Or.inr he.le)
  rw [Real.zero_rpow he.ne'] at ht
  have hd := ((ht.mul_const M).const_mul (∫ x, |α x|))
  rw [zero_mul, mul_zero] at hd
  refine squeeze_zero_norm' ?_ hd
  filter_upwards [eventually_le_atBot (⟨1/32, by norm_num⟩ : Spacing)] with r hr
  have hi := (hα.integrable_of_hasCompactSupport (μ := volume) (ring_compact hs)).abs
  exact (norm_integral_le_of_norm_le (hi.mul_const (r.val ^ (p-9) * M))
    (.of_forall (ring_control hs (h (r := r) hr)))).trans_eq (integral_mul_const _ _)

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window
end
