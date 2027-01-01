module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Taylor.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Discounted

/-! Apply the same scalar expansion to the signed and vacuum
rows before and after the discount by graph depth. -/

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
set_option maxHeartbeats 650000


def Runs (v : ℕ → Rooted F u r H η θ B) (a : Rooted F u r H η θ B) (t : ℝ) :=
  ∀ X h z i w, HasSum (fun k : ℕ => (t/2)^k • ((v k).atSupport X h).run z i w)
    ((a.atSupport X h).run z i w)

variable {U T b M : ℝ} {f : ℝ → Values F} {s : ℝ≥0}
    (h : η.val < θ.val) (p : Start.Local.Placement F u r U T b)
    (hc : 1 ≤ c) (d : Center f M s)

open Precision.Seed.Bare.Rooted (discounted discounted_run)

theorem runs (H : ℝ) : ∀ᶠ t in 𝓝 (0:ℝ),
    ‖d.scale*t‖ < 1 ∧ Runs (fun k => discounted h p hc (d.pieces k) H)
      (discounted h p hc (d.values t) H) (d.scale*t) := by
  filter_upwards [d.near] with t ht
  refine ⟨ht.2.1,fun X hX a j w => ?_⟩
  have hs := ((ht.2.2.2 j).mapL (p.signedMap a w)).mapL (Row.reduce hc (Row.depth w))
  simp only [discounted_run]
  rw [p.signedMap_pair] at hs
  exact hs.congr_fun fun k => by rw [map_smul,p.signedMap_pair,map_smul]; rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Taylor
end
