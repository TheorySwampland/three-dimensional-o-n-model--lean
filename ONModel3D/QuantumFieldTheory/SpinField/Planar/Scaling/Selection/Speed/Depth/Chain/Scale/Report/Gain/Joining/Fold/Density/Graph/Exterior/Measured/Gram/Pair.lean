module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Gram.Rows
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Wrap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Weight
import Mathlib.Tactic.Abel

/-! Express the Gram matrix through the unmasked zero-step bridge for the transported reader. This identifies the measured inverse before any approximation. -/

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


private theorem weight (a c : ℝ) (Y : Space Direction) :
    L ((algebraMap ℝ Direction a • X) * (algebraMap ℝ Direction c • Y)) =
      (a*c) • L (X*Y) := by
  rw [smul_mul_assoc,mul_smul_comm,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    Algebra.smul_def,map_mul (algebraMap ℝ Direction),mul_assoc]

variable [Fintype κ] [DecidableEq κ] {F : Frame κ}

theorem unit_pair (he : F.ends = b.ends) (hf : Fit F) :
    pairing b L Frame.unit = Flow.Joint.Density.bridgeMatrix F
      (L ∘ state b L (dual b L) F) 0 := by
  ext i j : 1
  rw [pairing,Matrix.of_apply,Flow.Joint.Density.Wall.rear he,
    Flow.Joint.Density.Wall.front he,sum_mul,map_sum,Flow.Joint.Density.bridgeMatrix,
    Matrix.of_apply,Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum,map_sum]
  refine sum_congr rfl fun v _ => ?_
  have hu := (F.topWord_plain u Frame.unit.2).join (F.lowWord_plain v)
  rw [Function.comp_apply,Frame.bridge_zero,state_plain b L _ hf (hf.pair u v) hu,
    Flow.Mark.word_join]
  exact weight ..

theorem pair (he : F.ends = b.ends) (hf : Fit F) :
    pairing b L g = Flow.Joint.Density.bridgeMatrix F
      (localize L g ∘ state b (localize L g) (dual b (localize L g)) F) 0 := by
  rw [← unit_pair b _ he hf,gram,origin]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Gram
end
