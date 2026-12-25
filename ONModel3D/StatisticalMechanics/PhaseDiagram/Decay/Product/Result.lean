module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Wide
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Result

/-! The two-scale lower bound for the second charge without inputs,
non-gaussianity/reconnect/product.md, (3), for at most four components. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product

open MeasureTheory

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- From a wide record of the second charge to every later flat scale. -/
theorem jump (h : Threshold.BoundaryState β ν) (hN : N.val ≤ 4) (hij : i ≠ j) :
    ∃ δ > 0, ∃ c > 0, ∃ j₀ : ℕ, ∀ r ≥ j₀, ∀ s ≥ r,
      Merge.Wide (fun n => double i j ν (2 ^ n)) r → deficit ν (s + 1) - deficit ν s < δ →
        c * (4 : ℝ) ^ (-((s : ℝ) - r + deficit ν s - deficit ν r)) * double i j ν (2 ^ r) ≤
          double i j ν (2 ^ s) :=
  double_of_wide h hN hij (Growth.tensor_average h hij (by norm_num) (by norm_num) _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product
end
