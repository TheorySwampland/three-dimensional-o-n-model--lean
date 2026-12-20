module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Walk.Circle
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Walk.Parity
import Mathlib.Data.Nat.Choose.Sum

/-! Binomial expansion of the moments of a sum of two independent
coordinates in ising-ii/random.md, lines 126–132. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Walk

open MeasureTheory

theorem prod_moment {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : X → ℝ} {g : Y → ℝ} (hf : Continuous f) (hg : Continuous g) (n : ℕ) :
    (∫ p, (f p.1 + g p.2)^n ∂μ.prod ν) =
      convolution (fun j => ∫ x, (f x)^j ∂μ) (fun j => ∫ y, (g y)^j ∂ν) n := by
  have hi (j : ℕ) : Integrable
      (fun p : X × Y => (f p.1)^j * (g p.2)^(n-j) * (n.choose j : ℝ)) (μ.prod ν) :=
    ((((hf.comp continuous_fst).pow j).mul ((hg.comp continuous_snd).pow (n-j))).mul
      continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [add_pow, convolution]
  rw [integral_finsetSum _ (fun j _ => hi j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_mul_const, integral_prod_mul (fun x => (f x)^j) (fun y => (g y)^(n-j))]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Walk
