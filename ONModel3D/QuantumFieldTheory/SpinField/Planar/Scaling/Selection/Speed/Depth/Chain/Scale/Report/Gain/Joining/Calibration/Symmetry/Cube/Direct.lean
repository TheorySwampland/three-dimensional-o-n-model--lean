module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Pad
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Region

/-! Compare the exact real update with the dense row, before
the finite internal projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube

open Network Network.Flow Finset
open Slot (Mass Room)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Recovery
open Letter.Period.Magnetic.Recovery.Full.Step (site_center site_scale)
open Report (Step Active Mode)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {κ A Θ : Type} [Fintype A] [Fintype Θ] {F : Frame κ}
    {u Δ σ γ : ℝ} {m : ℕ}
    (S : Step F u Δ σ m A Θ)
    {h : Room F u S.η γ} {o : F.Tables}
    {Y : A → Mass F u} (hY : ∑ a, Y a = Report.vacuum F u S.η)
    (hi : Initial.Place.Invariant F (Flow.value F.cost F.period_pos o S.η.width))

include hY hi

theorem dense (s : Active m S.r) (j : Fin s.val.card → Mode A) :
    Same h o (Full.productMap S (Full.bundle S Y s j))
      ((Initial.Step.layout S s).product S.η S.protect S.region.small
        (fun i => Initial.Step.raw S.mark Y (j i))) := by
  intro O hO
  have he : Full.bundle S Y s j ∘ Full.index s = fun i => Initial.Step.raw S.mark Y (j i) :=
    funext (Full.bundle_index S Y s j)
  have ht := padded h o hO hi (Full.index_inj s) (Full.layout S) (Initial.Step.layout S s)
    (site_center S S.region s) (site_scale S S.region s) (Full.bundle S Y s j)
    (fun _ hl => Full.bundle_empty S Y s j hY hl)
  rw [he] at ht
  exact ht

theorem direct {K : Reference.Channel (width m) A} (hk : S.weights.Realizes K S.mark S.r)
    (hc : 1 < S.clearance) {x : Table.Map F.Tone} (hr : Gap.Release.Colors h o S x Y) (a : A) :
    Same h o (S.update x Y a) (Full.update S K Y a) := by
  rw [S.update_apply,Full.expansion S K Y a hk]
  refine same_sum fun _ => same_sum fun s => same_sum fun j => Same.smul ?_ _
  exact (release S s j hc hi hr).trans (dense S hY hi s j).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube
end
