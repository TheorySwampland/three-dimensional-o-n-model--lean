module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Outer
public import Mathlib.Order.Filter.Curry

/-! Read every delay of the same inserted row in one basis. At lag zero a
cylinder limit in each basis direction determines the whole operator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag

open Filter Module Network Selection.Path WordJet PowerSeries
open scoped Topology

variable {κ ι X I : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [Fintype I]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {F : Flow.Frame κ} {N : Flow.Tuning κ} {r : ℕ} {o : F.Tables} {V : Flow.Family → ℝ}
    (b : Basis I ℝ X) (B : F.Solvable ι N r o V)
    (E : ℕ → ℕ → List Signal.Mark → X → X → Direction)
    {l : Filter ℕ} {i j s n : ℕ}

def column (i j s : ℕ) : FormalMultilinearSeries ℝ X (Flow.Column X (ι → ℝ)) :=
  sampleColumn b (outer B E i j s)

theorem column_basis (u : I) (h : ∀ k, Arm.Graded fun x => E s j (marks F i j k) x (b u))
    (x : X) (a : ι) :
    column b B E i j s n (fun _ => x) (b u) a = coeff n (outer B E i j s x (b u) a) := by
  rw [column,on_basis,(outer_graded B E i j s (b u) h a).diagonal]

theorem column_limit (data : B.PeriodData) (axis : X ≃L[ℝ] (Fin r → ℝ))
    (h : ∀ j s k y, Arm.Graded fun x => E s j (marks F 0 j k) x y)
    (ht : ∀ y a, Tendsto (fun z : ℕ × ℕ => coeff 0 (outer B E 0 z.1 z.2 0 y a))
      (atTop.curry l) (𝓝 (data.column (axis y) a))) :
    Tendsto (fun z : ℕ × ℕ => origin (column b B E 0 z.1 z.2)) (atTop.curry l)
      (𝓝 (data.column.comp axis.toContinuousLinearMap)) :=
  sample_limit b (K := fun z : ℕ × ℕ => outer B E 0 z.1 z.2)
    (.of_forall fun z u => outer_graded B E 0 z.1 z.2 (b u) (fun k => h _ _ k _))
    (fun u => ht (b u))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag
end
