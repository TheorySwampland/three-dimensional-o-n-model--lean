module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Period.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Resolve.Arrays
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Current.Conjugate

/-! Keep the actual column and both analytic series together. The projected recurrence and the full drift derivative use the same matrix series. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Period

open Filter Meet Selection.Path Selection.Path.Series Network
open Move Secant
open Meet.Resolvent (Sequence)
open scoped Topology

variable {κ ι X : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Flow.Frame κ} {N : Flow.Tuning κ} {r : ℕ} {o : F.Tables} {V : Flow.Family → ℝ}
    {B : F.Solvable ι N r o V}

def Attained (data : B.PeriodData) (u : Flow.Wide) (l : Filter ℕ) (w J : ℕ → ℝ)
    (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))) (d : ℕ → X)
    (v : Family ℕ X X) (p : Family ℕ X (Table.Map F.Tone))
    (U : Family ℕ X (X →L[ℝ] (ι → ℝ))) : Prop :=
  let z := F.slice o u.width
  let P := outer_response data.project U
  ∃ m f, HasFPowerSeriesAt (B.equationAt u).period m z ∧
    HasFPowerSeriesAt (Flow.Joint.Change.solution B u) f z ∧
    BoundedCoeff l U ∧ Translates l w d U (fun s => U (s+1)) ∧
    Modulo l w v U (atTable f z p ⋄ P) ∧
    BoundedCoeff l P ∧ BoundedCoeff l (atTable m z p) ∧
    Modulo l w v (P ⋄ (Series.identity ℕ X X + Secant.derivative v))
      ((Series.identity ℕ X (Fin r → ℝ) + atTable m z p) ⋄ P) ∧
    Resolve.Recurs l w v (Series.identity ℕ X (Fin r → ℝ) + atTable m z p)
      (projected w J R data.project U) P

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Period
end
