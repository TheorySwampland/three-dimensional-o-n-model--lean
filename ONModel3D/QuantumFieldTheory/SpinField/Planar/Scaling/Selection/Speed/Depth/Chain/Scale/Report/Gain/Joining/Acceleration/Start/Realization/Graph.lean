module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Canonical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Actual

/-! The actual mixed graph and all its transported finite pattern words share a stationary analytic realization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization

open Network Network.Flow
open Network.Flow.Mark (Book Space token gram)
open Network.Flow.Grade (Physical Realizes matrixAt dualAt)
open Spherical
open Spherical.Mixed (Graph)
open Speed.Depth.Radial.Magnetic.Word
open Filter
open scoped Classical Topology

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq ι]
    {Z : ι → MvPowerSeries ι ℝ} {F : Frame κ}
    {L : Space (MvPowerSeries ι ℝ) →ₗ[MvPowerSeries ι ℝ] MvPowerSeries ι ℝ}
    {U : (ι → ℝ) → Space ℝ →ₗ[ℝ] ℝ}
    {D : Module.End (MvPowerSeries ι ℝ) (κ → MvPowerSeries ι ℝ)}
    (b : Book κ) (h : Physical Z L U) (hu : IsUnit (matrixAt F U 0))
    (hd : ∀ y, gram F L (D y) = y)

set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 200000

def scalar (b : Book κ) (F : Frame κ) (U : (ι → ℝ) → Space ℝ →ₗ[ℝ] ℝ)
    (g : Graph) (w : Atlas.Space) (z : ι → ℝ) :=
  g.value w b (U z) (dualAt F U z) F

include h hu

include hd in
theorem graph (g : Graph) (w : Atlas.Space) :
    Realizes Z (g.value w b L D F) (scalar b F U g w) := by
  unfold scalar Graph.value Graph.state
  simp only [Mark.Source.finish,Mark.Source.slot_token]
  refine Grade.program _ (g := fun z => Cut.Free.slot (U z) (g.tag w b F.ratio)
    (Book.key (s := form (kinds (g.place w))) (dualAt F U z))) ?_
  rintro (s|k)
  · simp only [Cut.Free.slot,← Mark.Source.list_word]
    exact h.realizes _
  exact h.real_dual hu hd _ _

theorem common :
    ∀ᶠ z in 𝓝 0, ∀ (g : Graph) (w : Atlas.Space), AnalyticAt ℝ (scalar b F U g w) z := by
  have ht := eventually_all.mpr fun i => eventually_all.mpr fun j =>
    ((h.dual hu).2 i j).eventually_analyticAt
  filter_upwards [h.analytic,ht] with z hz he g w
  unfold scalar Graph.value Graph.state
  simp only [Mark.Source.finish,Mark.Source.slot_token]
  refine Grade.program_analytic _ (g := fun y => Cut.Free.slot (U y) (g.tag w b F.ratio)
    (Book.key (s := form (kinds (g.place w))) (dualAt F U y))) ?_
  rintro (s|k)
  · simp only [Cut.Free.slot,← Mark.Source.list_word]
    exact hz _
  exact he _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization
end
