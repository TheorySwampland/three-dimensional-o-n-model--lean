module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Kernel.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Border.Action

/-! Test the moved low endpoint against any function of its unordered nodes, keeping the sign on the external color. -/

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

theorem tip (hf : Mark.Group.Band.Covariant sp e (Mark.column F ℝ))
    (g : Group3) (hx : rotate sp e g x = ε • y) (f : Finset Item → ℝ) :
    (∑ i, amplitude F x i * (polarity g.2 (F.lowWord i) *
        f ((nodes (F.lowWord i)).image (Cube.item g)))) =
      ε * ∑ i, amplitude F y i * f (nodes (F.lowWord i)) := by
  have he := congrArg (readNodes f) (Kernel.rotates hf g x)
  rw [hx,map_smul,map_smul,smul_eq_mul] at he
  simp only [Mark.fill_apply,Mark.column,map_sum,map_smul,Algebra.algebraMap_self,
    RingHom.id_apply,smul_eq_mul,action_plain g (F.lowWord_plain _),
    Turn.Column.read_word f (plain_turn g (F.lowWord_plain _)),Turn.Column.read_word f (F.lowWord_plain _),
    Cube.nodes] at he
  rw [← by_amplitude,← by_amplitude]
  exact he

theorem dual_tip (hf : Mark.Group.Band.Covariant sp e (Mark.column F ℝ))
    (g : Group3) (hx : rotate sp e g x = ε • y)
    {A : κ × κ → ℝ} (h : Crosses (rotate sp e g) A) (f : Finset Item → ℝ) :
    (∑ i, amplitude F (times A x) i * (polarity g.2 (F.lowWord i) *
        f ((nodes (F.lowWord i)).image (Cube.item g)))) =
      ε * ∑ i, amplitude F (times A y) i * f (nodes (F.lowWord i)) := by
  refine tip hf g ?_ f
  rw [h x,hx]
  funext i
  simp only [times,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Border
end
