module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Family.Realize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Family.Tip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Family.Sample

/-! Evaluate the unaltered inner word on the physical sample and retain the same outside observation on every path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Family

open Filter Network Network.Flow
open Acceleration.Start
open Acceleration.Start.Transfer (Pair Values)
open Letter.Period.Magnetic (N)
open scoped Classical Topology NNReal

variable {V B κ : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {δ : V → B} {F G : Frame κ} {T : Tuning κ} {c r u K : ℝ}
    {o : F.Tables} {g : G.Tables} {a : Wide}
    {x : B → Table.Map F.Tone} {y : B → Table.Map G.Tone}
    (e : ∀ w : B, Local.Repricing F G c a o g
      (fun t : ℝ => x (t • w)) (fun t : ℝ => y (t • w)))
    (hx : AnalyticAt ℝ x 0) (hy : AnalyticAt ℝ y 0)

open Transfer.RealArc (localKernel shellKernel)
open Seam (Represents)

include e hy in
theorem fixed (hs : Contact.Setup G T u) (b : Pair G) (δ : V → B) :
    Realizes δ G u r a c (fun i => Seam.Actual.fixed a (fun t => x (t • δ i)) o b) := by
  let z := fun i => Transfer.RealArc.sample G g a (fun t : ℝ => y (t • δ i))
  let D := fun i t => Seam.combine G b false a c (Seam.scalar G b (z i t)) (Seam.observe G b)
  refine ⟨D,combine G b false a c ((sample e hy δ).linear (Seam.scalar G b)) Across.fixed,
    fun i t => Seam.static_law hs b a c _,fun i => ?_⟩
  unfold Represents
  filter_upwards [Transfer.RealArc.sample_value (e (δ i))] with t ht X p hw hm ha f W hW
  exact Seam.combine_exact hs.fit hw hm hs.small ha (Seam.scalar_read hs.fit hs.templates hw hm b ht)
    (Seam.observe_read hs.fit hs.templates hw hm b hW)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Family
end
