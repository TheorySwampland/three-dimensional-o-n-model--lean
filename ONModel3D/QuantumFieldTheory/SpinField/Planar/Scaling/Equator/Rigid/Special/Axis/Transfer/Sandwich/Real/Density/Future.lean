module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Sandwich.Real.Density
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Diamond.Cone
import Mathlib.Topology.MetricSpace.Thickening

/-! The same shrinking letters suffice to test a distribution on the strict future cone. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe.Letter

open Filter MeasureTheory Metric QFTInfra.Foundation
open Projection.Inversion (future)
open scoped Topology

theorem dense_future (i : Fin 2) {f : SchwartzMap (Point 2) ℂ} (hf : HasCompactSupport ⇑f)
    (hs : tsupport ⇑f ⊆ future) (L : SchwartzMap (Point 2) ℂ →L[ℂ] ℂ)
    (h : ∀ n p, Projection.Inside future (⟨i,n,p⟩ : Letter).test →
      L (⟨i,n,p⟩ : Letter).entry.2 = 0) : L f = 0 := by
  obtain ⟨δ,hδ,hsub⟩ := hf.isCompact.exists_thickening_subset_open
    (show IsOpen future from Transfer.future_open 1) hs
  refine dense_of_eventually i hf L ?_
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)] with n hn x hx
  refine h n (Reading.event x) ⟨test_compact _,fun z hz => hsub ?_⟩
  exact mem_thickening_iff.mpr ⟨x,hx,(mem_closedBall.mp (tsupport_test_center i n x hz)).trans_lt hn⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe.Letter
end
