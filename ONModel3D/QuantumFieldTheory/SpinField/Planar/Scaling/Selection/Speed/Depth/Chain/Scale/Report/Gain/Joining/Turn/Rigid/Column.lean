module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Push

/-! The terminal low-word vector may therefore be applied to a function of a newly attached arm, with no choice of template representatives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid

open Finset Network Network.Flow
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 point_linear)
open Calibration.Symmetry
open Scaling.Selection.Letter.Period.Magnetic
open scoped Classical
variable {κ : Type} {F : Frame κ} (R : Rigid) {w v : Flow.Family} {q : Flow.Sphere}
    {n m k : ℕ} {A B : ℝ}

theorem column (hf : Fit F) {d : Fin F.ends.count → ℝ} (hd : Turn.Column.uniform F d)
    (g : Group3) (s : ℝ) (p q : Fin F.ends.count → ℝ)
    (hp : ∀ i j, nodes (F.lowWord i) = nodes (F.lowWord j) → p i = p j)
    (hq : ∀ i j, nodes (F.lowWord i) = nodes (F.lowWord j) → q i = q j)
    (he : ∀ i j, (nodes (F.lowWord i)).image (Cube.item g) = nodes (F.lowWord j) →
      p i = s * polarity g.2 (F.lowWord i) * q j) :
    (∑ i, d i * p i) = s * ∑ i, d i * q i := by
  refine weighted d d (fun i => polarity g.2 (F.lowWord i))
    (fun i => (nodes (F.lowWord i)).image (Cube.item g))
    (fun i => nodes (F.lowWord i)) s p q (fun i => Cube.square g.2 _)
    (hd g) ?_ hq he
  intro i j hi
  have hu := unturn g hi
  rw [hp i j hu]
  exact congrArg (· * p j) (signs_eq g hf ((hf.inner i).legal _) ((hf.inner j).legal _) hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid
end
