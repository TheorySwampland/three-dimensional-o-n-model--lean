module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Insert.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Ratio.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Term.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Ladder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Read.Word

/-! The target comparison for one arm length and one point.
The physical measurement keeps its actual spheres. On the signed
side, the inverse and each leg ratio use their own relative times. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Insertion.Estimate

open Network WordJet
open Network.Flow (Frame Wide Tuning Hulled)
open Network.Flow.Mark (Space Book)
open Flow.Joint.Density (bridgeMatrix)
open Meet.Resolvent (Sequence)
open scoped Classical

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {F : Frame κ}
    {o : F.Tables} {N : Tuning κ} {r : ℕ} {V : Flow.Family → ℝ}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Value (s : F.Solvable ι N r o V) (b : Book κ) (α : Wide)
    (R : Selection.Path.Series.Family ℕ X (Sequence (X × (E →L[ℝ] ℝ))))
    (q : Selection.Path.Series.Family ℕ X (Table.Map F.Tone))
    (t n k : ℕ) (x : X) (a : ℤ) (p : Hulled) (l : ℕ)
    (L : Space Direction →ₗ[Direction] Direction) (Z : ℝ) : Prop :=
  ∀ i : ι, testNorm k 1
    (point b L F (color b L F (fun c => s.spread (c,i)) l) p -
      Term.raw s (Read.word o α R q t n x a)
        (fun u => Arm.inverse (bridgeMatrix F (Read.word o α R q t n x (a+u)) 0))
        (fun u => Graph.Ratio.factor o α R q t n x (a+u) N.finer) l i p) ≤ Z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Insertion.Estimate
end
