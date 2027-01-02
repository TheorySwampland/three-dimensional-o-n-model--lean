module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Patch.Pair
import Mathlib.Tactic.Linarith

/-! A reserved spherical ball may be separated from an old entry or inside its hole. Both possibilities permit the same whole new graph in the given ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Inward

open Network Network.Flow
open Spherical Spherical.Projection
open Spherical.Mixed (Graph)
open Spherical.Atlas (Cell Space)
open Spherical.Projection.Registration (Model)
open Critical (Spacing)
open MeasureTheory
open scoped Classical Topology

variable {κ : Type} {F G : Frame κ} {M : Model F} {g v : Graph}
    {n : ℕ} {A : Finset (Cell n)} {p : Cell n} {d s r : ℝ} {y : Space}

set_option maxHeartbeats 1200000

def Clear (M : Model F) (g : Graph) (y : Space) (s : ℝ) :=
  ∀ i, s + M.guard*g.finalScale F.ratio.val i < dist y (g.point i) ∨
    dist y (g.point i) + s < g.holeScale M.guard i

def Inside (M : Model F) (v : Graph) (y : Space) (s : ℝ) :=
  ∀ i, dist (v.point i) y + M.guard*v.finalScale F.ratio.val i ≤ s

theorem Clear.mono (h : Clear M g y s) (hr : r ≤ s) : Clear M g y r := by
  intro i
  rcases h i with hi | hi
  · exact Or.inl ((add_le_add hr le_rfl).trans_lt hi)
  exact Or.inr ((add_le_add le_rfl hr).trans_lt hi)

theorem Clear.meets (h : Clear M g y s) (hv : Inside M v y s)
    (i : Fin g.word.1) (j : Fin v.word.1) :
    M.guard*g.finalScale F.ratio.val i + M.guard*v.finalScale F.ratio.val j <
      dist (g.point i) (v.point j) ∨
    dist (v.point j) (g.point i) + M.guard*v.finalScale F.ratio.val j <
      g.holeScale M.guard i := by
  rcases h i with hi | hi
  · left
    have hh := dist_triangle y (v.point j) (g.point i)
    rw [dist_comm y (v.point j),dist_comm (v.point j) (g.point i)] at hh
    linarith only [hh,hv j,hi]
  right
  linarith only [hi,hv j,dist_triangle (v.point j) y (g.point i)]

theorem Inside.at_cell (hv : Inside M v y s) (hp : dist y p.center + s ≤ M.radius*d)
    (i : Fin v.word.1) :
    dist (v.point i) p.center + M.guard*v.finalScale F.ratio.val i ≤ M.radius*d := by
  linarith only [hp,hv i,dist_triangle (v.point i) y p.center]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Inward
end
