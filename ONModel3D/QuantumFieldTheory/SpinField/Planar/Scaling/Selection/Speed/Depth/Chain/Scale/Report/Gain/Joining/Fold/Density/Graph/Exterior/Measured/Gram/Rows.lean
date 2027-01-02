module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Gram.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Border
import Mathlib.Tactic.Abel

/-! Read the feedback matrix and the vacuum row on the same unit sphere after transporting the reader. No translation or scaling invariance of the measured law is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Gram

open Network Network.Flow Finset WordJet
open Flow.Mark (Space Book affine placeLeg)
open Flow.Mark.Book (sphere)
open Reconcile.Dynamic (state dual erase packet pairing)
open scoped Classical Matrix

variable {κ : Type} (b : Book κ)
    (L : Space Direction →ₗ[Direction] Direction) (g q : Sphere)
    (X : Space Direction)


variable [Fintype κ] [DecidableEq κ] (F : Frame κ)

local notation "G" => dual b L
local notation "L₀" => localize L g
local notation "G₀" => dual b L₀

theorem column (n : ℕ) (i : κ) :
    crest F b L₀ G₀ q X n i =
      crest F b L G (position g q) (affine Direction g X) n i := by
  simp only [crest,Touch.rear,LinearMap.comp_apply,LinearMap.mul_apply',
    localize_apply,map_mul,rear,shell,marked]

theorem core (n : ℕ) :
    bridge F b L₀ G₀ Frame.unit n = bridge F b L G g n := by
  ext i j : 1
  simp only [bridge,Matrix.of_apply,column,resized,front,origin]

theorem dual_unit : G₀ Frame.unit = G g := by
  rw [inverse,origin]

theorem transfer (n : ℕ) :
    feedback F b L₀ G₀ Frame.unit n = feedback F b L G g n := by
  rw [feedback,core,dual_unit,feedback]

theorem empty (n : ℕ) :
    hollow F b L₀ G₀ Frame.unit n = hollow F b L G g n := by
  ext i j : 1
  simp only [hollow,Matrix.of_apply,column,origin,map_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Gram
end
