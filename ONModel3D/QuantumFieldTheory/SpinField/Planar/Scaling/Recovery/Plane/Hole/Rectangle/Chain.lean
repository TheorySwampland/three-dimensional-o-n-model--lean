module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Layer.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Rectangle.Frame

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Rectangle

open Filter Finset MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time.Light
open Scaling.Equator.Loop.Time
open Side

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {U : Ultrafilter ℕ} {V : Ultrafilter Index} {t : ℕ → ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hv : (V : Filter Index) ≤ mesh U)
    (ht : Tendsto t U atTop) (Y Z : Side → Layer.Region)
    (η : Light.Plane.physical hν hv ht)

/-- Peel off the top and bottom before separating the two shorter
side pieces. Each of the three products has only two tested columns. -/
theorem chain
    (h₁ : Layer.both hν hv ht Y Z η top {bottom,left,right})
    (h₂ : Layer.both hν hv ht Y Z η bottom {left,right})
    (h₃ : Layer.both hν hv ht Y Z η left {right}) :
    Layer.Chain hν hv ht Y Z η univ := by
  have hu : (univ : Finset Side) = {top,bottom,left,right} := by
    ext j
    cases j <;> simp
  rw [hu]
  exact .insert (by simp) h₁ (.insert (by simp) h₂ (.insert (by simp) h₃
    (Layer.single_chain hν hv ht Y Z η right)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Rectangle
end
