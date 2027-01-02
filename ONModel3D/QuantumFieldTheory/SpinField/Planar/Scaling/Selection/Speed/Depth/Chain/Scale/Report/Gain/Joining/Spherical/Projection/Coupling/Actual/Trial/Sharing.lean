module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Partition

/-! Split the integral on a chart by any finite measurable partition of
unity on the sphere. The pieces may depend on the input graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture

open Spherical
open Spherical.Atlas (chart_continuous chart_norm)
open UniqueCFT.Rigidity.Profile (Vector)
open MeasureTheory Filter
open scoped Topology Classical

variable {I : Type} [Fintype I]

structure Sharing (w : I → Atlas.Space → ℝ) : Prop where
  measurable : ∀ i, Measurable (w i)
  nonneg : ∀ i x, ‖x‖ = 1 → 0 ≤ w i x
  total : ∀ x, ‖x‖ = 1 → ∑ i, w i x = 1

variable {w : I → Atlas.Space → ℝ} (h : Sharing w)

include h

theorem Sharing.bound (i : I) {x : Atlas.Space} (hx : ‖x‖ = 1) : ‖w i x‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (h.nonneg i x hx)]
  exact (Finset.single_le_sum (f := fun j => w j x)
    (fun j _ => h.nonneg j x hx) (Finset.mem_univ i)).trans_eq (h.total x hx)

theorem Sharing.integrable (i : I) (z : Atlas.Space) {f : Vector → ℝ} (hf : Integrable f) :
    Integrable (fun y => w i (Atlas.chart z y) * f y) := by
  have hm : Measurable (fun y => w i (Atlas.chart z y)) :=
    (h.measurable i).comp (chart_continuous z).measurable
  exact hf.bdd_mul hm.aestronglyMeasurable (.of_forall fun y => h.bound i (chart_norm z y))

theorem Sharing.integral (z : Atlas.Space) {f : Vector → ℝ} (hf : Integrable f) :
    (∑ i, ∫ y, w i (Atlas.chart z y) * f y) = ∫ y, f y := by
  rw [← integral_finsetSum Finset.univ (fun i _ => h.integrable i z hf)]
  refine integral_congr_ae (.of_forall fun y => ?_)
  change (∑ i, w i (Atlas.chart z y) * f y) = f y
  rw [← Finset.sum_mul,h.total _ (chart_norm z y),one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture
end
