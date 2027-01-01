module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Ray
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window.Price

/-! The row one step past the first center and the central row of
the next chart are compared in the same detector coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap

open Filter Finset Reference Meet Meet.Reading
open scoped Topology Classical

variable {A X : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {S R j : ℕ → ℕ}

def following (R : ℕ → ℕ) (F : Jet.Laws A X S) (s : ℕ) :=
  (measured_rows (S := S) (fun t d x => F t x d (R t+1)) s).terms

def axis (D : Detector A X) (R : ℕ → ℕ) (F : Jet.Laws A X S) (s : ℕ) :
    FormalMultilinearSeries ℝ X X :=
  fun d => ((Test.tests A).cylinders.operator D).compContinuousMultilinearMap (following R F s d)

def again (D : Detector A X) (R : ℕ → ℕ) (F : Jet.Laws A X S) (s : ℕ) :=
  (measured_rows (Jet.row R F) (s+1)).terms.comp (axis D R F s)

def Agrees (l : Filter ℕ) (a : ℕ → ℝ) (j : ℕ → ℕ) (D : Detector A X)
    (R : ℕ → ℕ) (F : Jet.Laws A X S) : Prop :=
  ∀ k B M : ℕ, ∀ᶠ s in l, ∀ d ≤ k, ∀ x : X, ‖x‖ ≤ 1 →
    ∀ n ≤ ⌈Real.exp (B*window a s)⌉₊, ∀ f : Reverse.Test A n, (∀ u, |f u| ≤ 1) →
      |Window.evaluate n f (following R F (j s) d (fun _ => x)) -
        Window.evaluate n f (again D R F (j s) d (fun _ => x))| ≤ a s^M

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap
end
