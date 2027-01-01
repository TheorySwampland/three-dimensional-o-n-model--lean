module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Footprint.Registered

/-! The set of sites changes with the lattice. A common radius of
analyticity and uniform operator bound follow from a single
series in the repriced local space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open QFTInfra.Foundation (Point radius)
open Atlas (Space)
open MeasureTheory Set Metric
open scoped ENNReal

namespace Footprint

open Network Network.Flow Letter.Period.Magnetic
open Critical (Spacing)
open Registration
open Registration.Arm (Anchor)
open Mixed (Graph)

variable {κ : Type} {F F' : Frame κ} {u s K C ε : ℝ}
    {v : Space} {ρ a : Spacing} {M : Model F}

variable {l Δ : ℝ} {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (Y : ℝ → U →L[ℝ] Slot.Mass F' u)

namespace Mount

variable (e : Mount M F' u s a C ε l ρ) (z : Anchor v)

def packet (δ : ℝ) := (e.offer z).comp (Y δ)

theorem packet_bound (δ : ℝ) : ‖e.packet Y z δ‖ ≤ ‖Y δ‖ :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (e.contract z))

theorem series {P : FormalMultilinearSeries ℝ ℝ (U →L[ℝ] Slot.Mass F' u)} {r : ℝ≥0∞}
    (h : HasFPowerSeriesOnBall Y P Δ r) :
    ∃ P' : FormalMultilinearSeries ℝ ℝ (U →L[ℝ] N Graph), HasFPowerSeriesOnBall (e.packet Y z) P' Δ r :=
  ⟨_,(ContinuousLinearMap.compL ℝ U _ _ (e.offer z)).comp_hasFPowerSeriesOnBall h⟩

theorem analytic (h : AnalyticAt ℝ Y Δ) : AnalyticAt ℝ (e.packet Y z) Δ :=
  ((ContinuousLinearMap.compL ℝ U _ _ (e.offer z)).analyticAt _).comp h

end Mount

theorem uniform (h : AnalyticAt ℝ Y Δ) :
    ∀ᶠ δ in 𝓝 Δ, ∀ {l : ℝ} {ρ : Spacing} (e : Mount M F' u s a C ε l ρ)
      {v : Space} (z : Anchor v), ‖e.packet Y z δ‖ ≤ ‖Y Δ‖ + 1 := by
  filter_upwards [h.continuousAt.norm.tendsto.eventually_le_const
    (show ‖Y Δ‖ < ‖Y Δ‖ + 1 by exact lt_add_one _)] with δ hδ
  exact fun e _ z => (e.packet_bound Y z δ).trans hδ

end Footprint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
