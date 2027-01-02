module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Kernel.Matrix

/-! The band rotation takes a column of signed node evaluations to the original column of evaluations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Row

open Finset Network Network.Flow
open Mark (Space word)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3)
open Calibration.Symmetry
open Experiment.Price (action_plain plain_turn rotate)
open Turn.Column (readNodes read_word)
open Mark.Group.Band (Covariant)
open Network.Eliminate (low bandTurn)
open Critical
open Calibration.Parent.Seed
open scoped Classical RealInnerProductSpace

variable {κ ι : Type} [Fintype κ] [Fintype ι] {Q : FieldLaw 2} {Δ P : ℝ}
    {sp : Spectrum Q Δ} {e : OrthonormalBasis κ ℝ (low Q Δ P)}
    {u : κ → ι → ℝ} {w : ι → Flow.Family}

theorem inverse (g : Group3) (x y : κ → ℝ)
    (h : ∀ i, x i = ∑ j, ⟪e j,bandTurn sp.system sp.orthogonal g (e i)⟫ * y j) :
    rotate sp e g x = y := by
  have hx : rotate sp e g x = ∑ i, x i • rotate sp e g (Pi.single i 1) :=
    Mark.apply_vector (rotate sp e g).toLinearMap x
  funext k
  rw [hx,Finset.sum_apply]
  simp only [Pi.smul_apply,smul_eq_mul,Experiment.Price.rotate_apply,Coordinate.single,
    Coordinate.component,h,sum_mul]
  rw [sum_comm]
  calc
    _ = ∑ j, (∑ i, ⟪e j,bandTurn sp.system sp.orthogonal g (e i)⟫ *
        ⟪e k,bandTurn sp.system sp.orthogonal g (e i)⟫) * y j := by
      simp only [sum_mul]
      exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => mul_right_comm _ _ _
    _ = y k := by
      simp only [Kernel.orthogonal sp e g,ite_mul,one_mul,zero_mul]
      simp

theorem evaluate (hw : ∀ i, Plain (w i))
    (hx : Covariant sp e (fun i => ∑ j, u i j • word ℝ (w j))) (g : Group3)
    (f : Finset Item → ℝ) :
    rotate sp e g (fun i => ∑ j, u i j * (polarity g.2 (w j) *
      f ((nodes (w j)).image (Cube.item g)))) =
        fun i => ∑ j, u i j * f (nodes (w j)) := by
  apply inverse
  intro i
  have he := congrArg (readNodes f) (hx g i)
  simp only [map_sum,map_smul,Algebra.algebraMap_self,RingHom.id_apply,smul_eq_mul,
    action_plain g (hw _),read_word f (plain_turn g (hw _)),read_word f (hw _),Cube.nodes] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Integral.Row
end
