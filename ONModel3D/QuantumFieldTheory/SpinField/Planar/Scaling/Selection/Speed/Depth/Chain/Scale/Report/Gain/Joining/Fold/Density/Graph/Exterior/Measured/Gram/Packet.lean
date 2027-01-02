module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Gram.Affine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Packet
import Mathlib.Tactic.Abel

/-! Moving the reader instead of the letters preserves all the local inverses and each step of the marked transfer. -/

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


theorem gram :
    pairing b (localize L g) q = pairing b L (position g q) := by
  ext i j : 1
  rw [pairing,pairing,Matrix.of_apply,Matrix.of_apply,localize_apply,map_mul,rear,front]

variable [Fintype κ] [DecidableEq κ] (F : Frame κ)

theorem inverse :
    dual b (localize L g) q = dual b L (position g q) := by
  rw [dual,gram,dual]

theorem step :
    affine Direction g (erase b (localize L g) (dual b (localize L g)) q X) =
      erase b L (dual b L) (position g q) (affine Direction g X) := by
  simp only [Reconcile.Dynamic.erase,inverse,localize_apply,map_sub,map_sum,map_smul,map_mul,front,rear]

theorem marked (n : ℕ) :
    affine Direction g (Touch.through F b (localize L g) (dual b (localize L g)) q n X) =
      Touch.through F b L (dual b L) (position g q) n (affine Direction g X) := by
  rw [Touch.through_apply,Touch.through_apply]
  induction n with
  | zero => rfl
  | succ n ih => rw [packet,packet,step,ih,shell]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Gram
end
