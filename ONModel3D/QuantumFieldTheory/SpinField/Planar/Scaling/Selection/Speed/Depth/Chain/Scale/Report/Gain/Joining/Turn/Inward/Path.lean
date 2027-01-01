module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Inward.System
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Taylor.Contact

/-! Read every path in a common real neighborhood. For the mixed
schedule the additional kernel may depend on the atlas index. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Inward

open Finset
open scoped Classical

open Network Network.Flow MeasureTheory
open Letter.Period.Magnetic (N)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open QFTInfra.Foundation (Point)
open Network.Volume (Space)
open Recovery.Letter.Restart.Symmetry (Group3 Signed site point_linear point_linear_apply)
open Calibration.Symmetry
open Acceleration.Support (Fiber)
open Acceleration.Start.Local (region region_measurable)
open Stress.Fixed.Construction.Mesh.Root (nearest)
open scoped Classical

variable {κ : Type} {F : Frame κ} {X Y : Finset Site} {g : Group3}
    {u r U T b : ℝ} {η θ : Wide}

open Filter
open Acceleration.Start.Local (Placement Coefficients amplitude)
open Precision.Seed.Bare (Rooted)
open Acceleration.Taylor (Center mixed)
open scoped Topology NNReal

variable [Fintype κ] {c H M δ K : ℝ} {s : ℝ≥0} {f : ℝ → Coefficients.Values F}
    (hw : η.val < θ.val) (p : Placement F (r*(1/2+δ)) r U T b) (hc : 1 ≤ c)
    (d : Center f M s) (C L : ℝ) (hH : 0 ≤ H)
    {ι : Type*} {l : Filter ι} [l.NeBot] {z : ι → ℝ}
    (hz : Tendsto z l (𝓝[≠] 0))
    (he : ∀ᶠ i in l, ∃ w, Experiment.Price.Fixed F w ∧ (f (z i)).1 = amplitude F w)

include hz he

theorem pure_path :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, Seed.Symmetric ((Acceleration.Taylor.pure hw p hc d C L hH).path i t) := by
  filter_upwards [d.near] with t ht
  intro _
  exact (body hw p hc (d.values t) ht.2.2.1 ht.1 hz he).system C L hH

theorem mixed_path (E : Rooted F (r*(1/2+δ)) r H η θ K) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ J : Rooted F (r*(1/2+δ)) r H η θ K, Seed.Invariant J →
      Seed.Symmetric ((mixed hw p hc d C L hH E).path J t) := by
  filter_upwards [d.near] with t ht
  intro J hJ
  exact ((body hw p hc (d.values t) ht.2.2.1 ht.1 hz he).add hJ).system C L hH

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Inward
end
