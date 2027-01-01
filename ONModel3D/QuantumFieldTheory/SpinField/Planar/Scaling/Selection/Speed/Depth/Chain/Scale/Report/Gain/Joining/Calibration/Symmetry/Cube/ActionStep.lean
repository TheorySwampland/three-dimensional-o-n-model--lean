module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Direct
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Action

/-! Apply the internal projection after compressing magnetic colours.
The uncompressed row is fixed by this projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube

open Network Network.Flow
open Recovery.Letter.Restart.Symmetry (Group3)
open Slot (Mass Room)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Recovery
open Letter.Packet.Field.Symmetry (Compatible)
open Report (Step)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {κ A Θ : Type} [Fintype A] [Fintype Θ] {F : Frame κ}
    {u Δ σ γ : ℝ} {m : ℕ} (S : Step F u Δ σ m A Θ)
    {h : Room F u S.η γ} {o : F.Tables}
    {K : Reference.Channel (width m) A} {ρ : Group3 →* Equiv.Perm A}

set_option maxHeartbeats 700000 in
theorem action_step (hi : Initial.Place.Invariant F (Flow.value F.cost F.period_pos o S.η.width))
    (hp : Preserves F (Flow.value F.cost F.period_pos o S.η.width))
    (hk : S.weights.Realizes K S.mark S.r) (hb : Compatible ρ K)
    (hc : 1 < S.clearance) {x : Table.Map F.Tone} {Y : A → Mass F u}
    (hy : Full.Step.normalized ρ S.η Y) (hr : Gap.Release.Colors h o S x Y) (a : A) :
    Same h o (S.action (Initial.Orbit.project ρ) x Y a) (Full.update S K Y a) := by
  have ht : Initial.Orbit.project ρ (Full.update S K Y) = Full.update S K Y :=
    by
      have he : Full.update S K Y = Full.process S K (Full.layout S) S.η Y := rfl
      rw [he]
      exact Full.update_fixed S K ρ hb (Full.layout S) S.η Y hy.2
  rw [← ht]
  exact project hp ρ (direct S hy.1 hi hk hc hr) a

theorem update_same (hi : Initial.Place.Invariant F (Flow.value F.cost F.period_pos o S.η.width))
    (K : Reference.Channel (width m) A) {Y Z : A → Mass F u}
    (he : ∀ i, Same h o (Y i) (Z i)) (a : A) :
    Same h o (Full.update S K Y a) (Full.update S K Z a) := by
  rw [Full.update,Full.update]
  exact same_sum fun _ => Same.smul (same_product hi (Full.layout S) (fun _ => he _)) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube
end
