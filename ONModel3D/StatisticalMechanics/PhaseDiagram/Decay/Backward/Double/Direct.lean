module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Double.First
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Double.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Constant.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Combine.Floor
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Result

/-! The axial two-point function of three and more components from the outputs of the module
`Selector` and one lower bound with two far legs, arrival/mixed.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Double

open Filter MeasureTheory
open Threshold (BoundaryState)
open Far (Selected)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The comparison of two scales on still intervals from the bound with two far legs. -/
theorem inward_of_second (hN : 3 ≤ N.val) (h : BoundaryState β ν) (hij : i ≠ j)
    (hq : Combine.Quadratic ν) (hs : Selected i j ν)
    (h2 : ∃ C₁ : ℝ, ∀ C, C₁ ≤ C → Far.Mixed.Second i j ν (1 / 16) (1 / 8) C) :
    ∃ C₀, ∀ C, C₀ ≤ C → Combine.Inward i j ν (1 / 16) (1 / 8) C := by
  obtain ⟨C₁, h2⟩ := h2
  obtain ⟨C₂, hC₂⟩ := Far.Mixed.average_of_second (by omega) h hij hq
    (by norm_num : (0 : ℝ) < 1 / 16) (by norm_num : (1 : ℝ) / 16 < 1 / 8)
  refine inward_of_average hN h hij hq ⟨max C₁ C₂, fun C hC => ?_⟩
  exact hC₂ C ((le_max_right _ _).trans hC)
    (first (by omega) h hij hq hs.steady hs.smooth hs.replace C) (h2 C ((le_max_left _ _).trans hC))

theorem direct_of_second (hN : 3 ≤ N.val) (h : BoundaryState β ν) (hij : i ≠ j)
    (hq : Combine.Quadratic ν) (hs : Selected i j ν)
    (h2 : ∃ C₁ : ℝ, ∀ C, C₁ ≤ C → Far.Mixed.Second i j ν (1 / 16) (1 / 8) C) : Combine.Direct i j ν := by
  obtain ⟨C₀, h3⟩ := inward_of_second hN h hij hq hs h2
  exact .of_constant h hij (Contact.touch_bound h hN hij)
    (Far.Constant.constant_of_selected hN h hij hq hs)
    ⟨1 / 16, 1 / 8, C₀, by norm_num, by norm_num, h3⟩

/-- On every axis the two-point function is `o(1/R)`, if in the opposite case the module
`Selector` has its outputs and the bound with two far legs holds. -/
theorem axial_decay_of_second (hN : 3 ≤ N.val) (h : BoundaryState β ν) (hij : i ≠ j)
    (hs : Combine.Quadratic ν → Selected i j ν)
    (h2 : Combine.Quadratic ν →
      ∃ C₁ : ℝ, ∀ C, C₁ ≤ C → Far.Mixed.Second i j ν (1 / 16) (1 / 8) C) (k : Fin 3) :
    Tendsto (fun R : ℕ => (R : ℝ) * spinTwoPoint ν (Pi.single k (R : ℤ))) atTop (𝓝 0) :=
  Combine.axial_decay_direct (by omega) h hij
    (fun hq => direct_of_second hN h hij hq (hs hq) (h2 hq)) k

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Double
end
