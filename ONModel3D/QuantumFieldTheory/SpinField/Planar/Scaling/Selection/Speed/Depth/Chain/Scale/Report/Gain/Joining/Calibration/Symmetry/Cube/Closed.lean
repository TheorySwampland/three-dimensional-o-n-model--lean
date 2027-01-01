module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Trial

/-! A stationary vector fixed in all exterior tests furnishes
one transformed trial for every group element. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube

open Network Network.Flow
open Recovery.Letter.Restart.Symmetry (Group3)
open Slot (Mass Room)
open Letter.Period.Magnetic
open Initial.Place (Invariant)
open Gap.Physical (Block)
open Gap.Ready (Trial)
open scoped Classical

variable {κ A : Type} [Fintype A] {F : Frame κ} {u γ t : ℝ} {η : Wide} {m : ℕ}
    {β : Group3 →* Equiv.Perm A} (b : Block F m u t)
    (h : Room F u η γ) (o : F.Tables)
    (hi : Invariant F (Flow.value F.cost F.period_pos o η.width))
    (hp : Preserves F (Flow.value F.cost F.period_pos o η.width))
    {U : A → Mass F u} (hf : Fixed β h o U)

include hi hp hf

set_option maxHeartbeats 700000 in
theorem closed : Symmetry.Closed β action (Gap.Ready.table b h o U) := by
  intro T g
  have ho := Cover.of_remote (trial β g T).far h.upper
  refine ⟨trial β g T,factor g T,factor_ne g T,trial_source β g T,?_,?_,?_⟩
  · intro w
    dsimp only [Gap.Ready.table,Gap.Physical.Block.table]
    rw [read_new,read_old h o hi]
    exact base β g b h o hi ho (turn_input g h o hp T) hf T.pad w
  · intro i w
    dsimp only [Gap.Ready.table,Gap.Physical.Block.table]
    rw [read_new,read_old h o hi,trial_source]
    exact variation β g b h o hi ho (turn_input g h o hp T) hf T.source i T.pad w
  intro x
  dsimp only [Gap.Ready.table,Gap.Physical.Block.table]
  rw [read_new,read_old h o hi]
  exact turn_test g h o hp T x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube
end
