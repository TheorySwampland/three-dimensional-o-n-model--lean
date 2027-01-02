module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Cut.Facing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Cut.Matrix
import Mathlib.Tactic.Ring

/-! The same two changes of basis operate on every site of the
original pairing, including the matrix increment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Seam

open Finset Cut Network Diagram WordJet PowerSeries TrivSqZeroExt
open Network.Flow.Mark (Book)
open scoped Classical Matrix

variable {κ : Type} [Fintype κ] {s : Shape} (b : Book κ) (i : Chain s) (l : ℕ)

def left (E : Flow.Ends κ) : Matrix κ (Fin E.count) Direction :=
  Matrix.of fun c a => C (E.left c a)

def right (E : Flow.Ends κ) : Matrix κ (Fin E.count) Direction :=
  Matrix.of fun c a => C (E.right c a)

def panelMatrix (E : Flow.Ends κ) (h : Multiset (Atom s) → Direction) :
    Matrix (Fin E.count) (Fin E.count) Direction :=
  Matrix.of fun a c => h (panel i l (E.outer a) + panel i l (E.inner c))

theorem pair_matrix (h : Multiset (Atom s) → Direction) :
    ((b.scheme s).wall i l).matrix C h =
      left b.ends * panelMatrix i l b.ends h * (right b.ends)ᵀ := by
  ext a c : 1
  rw [facing]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,left,right,panelMatrix,Matrix.of_apply,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

variable (u v t : Slot (Atom s) (Key s κ) → Direction)
    (A : Program (Atom s) (Key s κ))

theorem inside_vector :
    (fun k => read t (fst (state u v (A.mul (((b.scheme s).wall i l).inside k))))) =
      right b.ends *ᵥ (fun a => cap i l u v t A (b.ends.inner a)) :=
  funext (cap_inside b i l u v t A)

theorem outside_vector :
    (fun k => read t (fst (state u v ((((b.scheme s).wall i l).outside k).mul A)))) =
      left b.ends *ᵥ (fun a => cap i l u v t A (b.ends.outer a)) :=
  funext (cap_outside b i l u v t A)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Seam
end
