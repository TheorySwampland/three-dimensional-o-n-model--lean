module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Branch

/-! A real analytic curve through the base automatically satisfies the
first-order estimate used by the stationary background. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open Filter Network Network.Flow
open scoped Topology

namespace Shrink

theorem arc_bound {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : ℝ → V} {x : V} (h₀ : g 0 = x) (ha : AnalyticAt ℝ g 0) :
    ∃ C > (0:ℝ), ∀ᶠ t in 𝓝 (0:ℝ), ‖x - g t‖ ≤ C * ‖t‖ := by
  obtain ⟨C,hC,h⟩ := ha.hasStrictFDerivAt.isBigO_sub.exists_pos
  have ht : Tendsto (fun t : ℝ => ((0:ℝ),t)) (𝓝 0) (𝓝 (0,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  refine ⟨C,hC,?_⟩
  filter_upwards [ht.eventually h.bound] with t he
  change ‖g 0 - g t‖ ≤ C * ‖(0:ℝ)-t‖ at he
  simpa only [h₀,zero_sub,norm_neg] using he

end Shrink

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
