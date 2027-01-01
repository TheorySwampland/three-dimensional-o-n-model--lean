module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Taylor.Silent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Taylor.Insertion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Common

/-! The forgetful map from the bare positions to unmarked
tokens commutes with moving the center of expansion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Taylor

open Filter
open scoped Topology

open scoped NNReal ENNReal
open Finset Function

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

open Network Network.Flow
open Start.Local (Coefficients)
open Start.Local.Coefficients (Values)

open Support (Fiber)
open Precision.Seed (Bare)
open Precision.Seed.Bare (Rooted)
open Precision.Count (Connected)
open Letter.Period.Magnetic (N)
open Start.Local (Row)
open scoped Classical
variable {κ ι : Type} {F : Frame κ} {u r H C B K t c δ : ℝ} {η θ : Wide}
    {X : Finset Site}
set_option maxHeartbeats 160000


open Precision.Seed (mark reduce)

theorem Runs.project {P : ℕ → Rooted F (r*(1/2+δ)) r H η θ B}
    {I : Rooted F (r*(1/2+δ)) r H η θ B} (h : Runs P I t)
    (C L : ℝ) (hH : 0 ≤ H) (hX : Connected H X) :
    Tracks (fun n => ((P n).system C L hH).insertion X hX)
      ((I.system C L hH).insertion X hX) t := by
  intro a i w
  let T := N.reindex (Bare.track (F := F) (u := r*(1/2+δ)) (r := r) (X := X)
    (mark w).1) (Bare.measurable_track (mark w).1)
  let L₀ := reduce F (r*(1/2+δ)) r X
  have hs := ((h X hX a i (mark w).2).mapL T).mapL L₀
  exact hs.congr_fun fun _ => by rw [map_smul,map_smul]; rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Taylor
end
