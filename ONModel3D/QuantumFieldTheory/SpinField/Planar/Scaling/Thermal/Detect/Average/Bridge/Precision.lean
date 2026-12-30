module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.High.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.High.Precision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Discount
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Fact

/-! A single reduction in radius fits the budget for the chosen moment,
in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Bridge

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Bridge

variable {β : ℝ}

noncomputable section

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open NonGaussian (boxSum twoPoint)

open NonGaussian.Bridge (freeGraph response_le_twoPoint)
open NonGaussian.Bridge.Prediction (observedSites)
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
variable {c : Site} {r m : ℕ} {Λ J S U V : Finset Site} {H : ℝ}
    {μ : ProbabilityMeasure (SpinConfiguration 2)}

variable (β) in
variable [Coupling β] in
/-- The mass of walks avoiding the exact record, as a fraction of
the infinite free two-point function, extended by zero off the graph. -/
def miss (μ : ProbabilityMeasure (SpinConfiguration 2)) (S : Finset Site) (x y : Site)
    (Λ : Finset Site) : ℝ :=
  if hx : x ∈ Λ then
    if hy : y ∈ Λ then Channel.fraction (NonGaussian.Bridge.freeGraph (coupling_pos β).le Λ) (NonGaussian.Bridge.Prediction.observedSites Λ S)
      ⟨x,hx⟩ ⟨y,hy⟩ (NonGaussian.twoPoint μ (y-x)) else 0
  else 0

variable [Coupling β] in
theorem miss_at (μ : ProbabilityMeasure (SpinConfiguration 2)) (S : Finset Site) (x y : ↥Λ) :
    miss β μ S x.val y.val Λ =
      Channel.fraction (NonGaussian.Bridge.freeGraph (coupling_pos β).le Λ) (NonGaussian.Bridge.Prediction.observedSites Λ S) x y
        (NonGaussian.twoPoint μ (y.val-x.val)) := by
  simp [miss]

variable [Coupling β] in
theorem miss_bounds (hμ : Row β μ) (S : Finset Site)
    (x y : Site) (Λ : Finset Site) : miss β μ S x y Λ ∈ Set.Icc (0:ℝ) 1 := by
  by_cases hx : x ∈ Λ
  · by_cases hy : y ∈ Λ
    · rw [miss_at μ S (⟨x,hx⟩ : ↥Λ) ⟨y,hy⟩]
      exact Channel.fraction_bounds _ _ _ _ (hμ.response_le_twoPoint le_rfl _ _)
    simp [miss, hx, hy]
  simp [miss, hx]

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Bridge
end
