module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Project.Cost.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Assembly.Splice

/-! The cost of resampling a hole is twice the difference between
the square reading against the vacuum and the corresponding quadratic
reading against itself. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Project

open MeasureTheory UniqueCFT.Entropy
open Scaling.Equator.Loop.Time.Light.Wave (full)
open scoped InnerProductSpace

theorem rootCost_eq {α : Type} [DecidableEq α] (μ : ProbabilityMeasure (α → Bool))
    {D Y : Finset α} (hy : Y ⊆ D) (u f : Pattern D → ℝ) (hu : ∀ p, 0 ≤ u p) :
    let e := Assembly.divide hy
    let p := fun x y => weight μ (e.symm (x,y))
    let q := fun x y => u (e.symm (x,y)) ^ 2
    let h := fun x y => f (e.symm (x,y))
    Variance.rootCost p q h =
      2 * ((inner ℂ (read μ D (fun r => f r^2)) (T D Y u (full μ D))).re -
        (inner ℂ (read μ D f) (T D Y u (read μ D f))).re) :=
  rootCost_eq_of_equiv μ u (Assembly.divide hy) (fun _ => rfl) f hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Project
end
