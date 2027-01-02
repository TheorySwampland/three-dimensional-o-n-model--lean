module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Accurate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree.Dilate

/-! Simultaneously rescale the reader and its real Gram matrix. The elementary erasure and its repeated wall packet then commute with the same transport. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure

open Network Network.Flow Network.Flow.Mark WordJet
open Critical (Spacing)
open Reconcile.Dynamic (state dual erase packet rule evaluates pairing)
open Flow.Mark.Book (motion sphere)
open scoped Classical

variable {κ : Type} {F : Frame κ} (b : Book κ) (L : Space Direction →ₗ[Direction] Direction)
    (a B : Spacing) {v : Flow.Family} {t : F.Tone}

def scaled : Space Direction →ₗ[Direction] Direction :=
  L.comp (Flow.Mark.move Direction a).toLinearMap

theorem scaled_apply (x : Space Direction) :
    scaled L a x = L (Flow.Mark.move Direction a x) := rfl

theorem matrix (g : Sphere) : pairing b (scaled L a) g = pairing b L (motion a g) := by
  ext i j : 1
  simp only [pairing,Matrix.of_apply,scaled_apply,map_mul,Book.move_rear,Book.move_front]

variable [Fintype κ] [DecidableEq κ]

theorem inverse (g : Sphere) : dual b (scaled L a) g = dual b L (motion a g) := by
  rw [dual,matrix,dual]

theorem move_erase (g : Sphere) (x : Space Direction) :
    Flow.Mark.move Direction a (erase b (scaled L a) (dual b (scaled L a)) g x) =
      erase b L (dual b L) (motion a g) (Flow.Mark.move Direction a x) := by
  simp only [erase,inverse,scaled_apply,map_sub,map_sum,map_smul,map_mul,
    Book.move_front,Book.move_rear]

theorem move_packet (g : Sphere) (x : Space Direction) (n : ℕ) :
    Flow.Mark.move Direction a (packet b (scaled L a) (dual b (scaled L a)) B g x n) =
      packet b L (dual b L) B (motion a g) (Flow.Mark.move Direction a x) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [packet,packet,move_erase,ih,Book.sphere_motion]

theorem move_rule (i : Item) (x : Space Direction) :
    rule b L (dual b L) B (i.scale a) (Flow.Mark.move Direction a x) =
      Flow.Mark.move Direction a (rule b (scaled L a) (dual b (scaled L a)) B i x) := by
  rcases i with z | ⟨z,r,n⟩
  · rw [rule,map_mul,move_token]
    rfl
  exact (move_packet b L a B (z,r) x (n+1)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure
end
