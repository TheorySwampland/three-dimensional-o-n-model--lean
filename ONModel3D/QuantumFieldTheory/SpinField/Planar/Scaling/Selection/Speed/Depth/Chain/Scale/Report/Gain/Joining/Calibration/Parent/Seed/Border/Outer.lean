module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Kernel.Matrix

/-! Apply the fixed transposed response to a test on the outer endpoint, retaining both its node set and its polarity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Border

open Finset Network Network.Flow
open Eliminate (low)
open Mark (Space word fill)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Mark.Group (action)
open Recovery.Letter.Restart.Symmetry (Group3)
open Calibration.Symmetry
open Turn.Column (readNodes by_amplitude)
open Experiment.Price (rotate action_plain plain_turn)
open Acceleration.Start.Local (amplitude)
open Critical
open scoped Classical

variable {κ : Type} [Fintype κ] {F : Frame κ} {Q : FieldLaw 2} {Δ P : ℝ}
    {sp : Flow.Spectrum Q Δ} {e : OrthonormalBasis κ ℝ (low Q Δ P)}
    {x y : κ → ℝ} {ε : ℝ}

theorem fold_outer (F : Frame κ) (x : κ → ℝ) (v : Fin F.ends.count → ℝ) :
    (∑ i, (∑ k, F.ends.left k i * x k) * v i) = ∑ k, x k * ∑ i, F.ends.left k i * v i := by
  simp only [sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ac_rfl

theorem outer (hf : Mark.Group.Band.Covariant sp e (Kernel.rear F))
    (g : Group3) (hx : rotate sp e g x = x) (f : Finset Item → ℝ) :
    (∑ i, (∑ k, F.ends.left k i * x k) * (polarity g.2 (F.topWord i Frame.unit.2) *
        f ((nodes (F.topWord i Frame.unit.2)).image (Cube.item g)))) =
      ∑ i, (∑ k, F.ends.left k i * x k) * f (nodes (F.topWord i Frame.unit.2)) := by
  have he := congrArg (readNodes f) (Kernel.rotates hf g x)
  simp only [hx,Mark.fill_apply,Kernel.rear,map_sum,map_smul,
    smul_eq_mul,action_plain g (F.topWord_plain _ Frame.unit.2),
    Turn.Column.read_word f (plain_turn g (F.topWord_plain _ Frame.unit.2)),
    Turn.Column.read_word f (F.topWord_plain _ Frame.unit.2),Cube.nodes] at he
  rw [fold_outer,fold_outer]
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Border
end
