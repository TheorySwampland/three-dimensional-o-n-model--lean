module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Family.Map
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Endpoints
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Applied

/-! Compose the actual seam, averaging, tip and correction operators before restricting them to the individual paths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Family

open Filter Network Network.Flow MeasureTheory
open Acceleration.Start
open Acceleration.Start.Transfer (Pair Values)
open Acceleration.Start.Transfer.Shell (Root)
open Acceleration.Start.Seam (Reading Represents)
open Letter.Period.Magnetic (N)
open scoped Classical Topology NNReal

variable {V B κ : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {δ : V → B} {F : Frame κ} {a : Wide} {c r u : ℝ}

variable {z : V → ℝ → Table.Map Flow.Family} {D : V → ℝ → Seam.Operator}
    {L : V → ℝ → Transfer.Kernel}

theorem combine (F : Frame κ) (b : Pair F) (j : Bool) (a : Wide) (c : ℝ)
    {z : V → ℝ → Table.Map Root} (hz : Across δ z) (hd : Across δ D) :
    Across δ (fun i t => Seam.combine F b j a c (z i t) (D i t)) :=
  (Across.const δ c).smul (Across.times hz (Across.comp Across.fixed hd))

theorem opposite (F : Frame κ) (T : Tuning κ) (b : Pair F) (a : Wide) (c : ℝ)
    (hz : Across δ z) (hd : Across δ L) :
    Across δ (fun i t => Seam.Opposite.opposite F T b a c (z i t) (L i t)) :=
  (Across.const δ c).smul (Across.times (hz.linear (Seam.scalar F b))
    (Across.comp Across.fixed hd))

theorem touched (b : Pair F) (l : Seam.Tip.Leg F b) (a : Wide) (c : ℝ)
    (hz : Across δ z) (hd : Across δ D) :
    Across δ (fun i t => Seam.Tip.touched b l a c (z i t) (D i t)) :=
  combine F b false a c (hz.linear (Seam.scalar F b)) (Across.comp Across.fixed hd)

theorem correction (T : Tuning κ) (j : Contact.End F) (c : ℝ) {d : ℕ} (k : Fin d)
    {z : V → ℝ → Table.Map (Contact.Index d)} (hz : Across δ z) :
    Across δ (fun i t => Seam.Tip.correction T j c k (z i t)) :=
  Across.comp Across.fixed (Across.times
    (hz.linear (N.pre (Seam.Tip.sample k) (Seam.Tip.measurable_sample k))) Across.fixed)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Family
end
