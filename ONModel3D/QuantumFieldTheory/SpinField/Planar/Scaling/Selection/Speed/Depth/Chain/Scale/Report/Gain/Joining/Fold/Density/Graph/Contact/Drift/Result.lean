module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Drift.Align

/-! Noncommensurate soft and long units use the same finite reference clock. The only error is the comparison of the two original references at their common microscopic end. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Drift

open Finset Network Network.Flow
open Flow.Mark (Space Book)
open Flow.Mark.Book (sphere)
open WordJet
open scoped Matrix Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    (F : Frame κ)

variable (u : Column Direction) (a : Color Direction)
    (f : Sphere → ℕ → Direction) (g : Sphere) (c d : Fin 2)
    {k T m : ℕ} {ε : ℝ}

theorem result (ht : 2 ≤ T) (he : 0 ≤ ε) (hp : Grouped F u f c d)
    (hs : Small F f g k (T*F.long) m ε) :
    testNorm k 1 ((∑ i ∈ range F.long,
        cut F f (fun q => a q d c) (earlier F g i) m (T*F.long)) -
      ∑ i ∈ range m, change F u a (earlier F g i) c d T) ≤ toll F m * ε := by
  simp only [aligned F u a f _ c d hp ht]
  exact compare F f _ g (Nat.le_mul_of_pos_left _ (by omega)) he hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Drift
end
