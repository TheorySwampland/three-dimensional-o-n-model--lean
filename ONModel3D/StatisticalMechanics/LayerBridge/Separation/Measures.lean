module

public import ONModel3D.StatisticalMechanics.LayerBridge.Separation.Proxy
public import ONModel3D.StatisticalMechanics.LayerBridge.Separation.Support
public import ONModel3D.StatisticalMechanics.LayerBridge.Separation.Tensor
public import ONModel3D.StatisticalMechanics.LayerBridge.Separation.Diagonal

/-! Express the separated-row bounds as inequalities on continuous tests.
They give almost everywhere density comparisons, os/vector/bridge.md,
lines 21–35 and 61. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Separation

open Filter MeasureTheory
open scoped Topology

open PhaseDiagram Prism LayerChain
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

variable {N : ℕ+} {i j : Fin N} {k : Fin 3} {β E ε : ℝ}
    {μ ν ρ : ProbabilityMeasure (SpinConfiguration N)} {B D : Finset Site}
variable {a b c : ℤ}

def PairUpper (k : Fin 3) (B : Finset Site) (a c : ℤ)
    (μ ν : ProbabilityMeasure (SpinConfiguration N)) (E : ℝ) : Prop :=
  ∀ F : C(Pattern N B × Pattern N B,ℝ), (∀ x, 0 ≤ F x) →
    (∫ σ, F (rowAt k B a σ,rowAt k B c σ) ∂μ.toMeasure) ≤
      Real.exp E * ∫ z, F z ∂(rowLaw B ν).toMeasure.prod (rowLaw B ν).toMeasure

def TripleLower (k : Fin 3) (B : Finset Site) (a b c : ℤ)
    (μ ν : ProbabilityMeasure (SpinConfiguration N)) (E : ℝ) : Prop :=
  ∀ F : C(Pattern N B × Pattern N B × Pattern N B,ℝ), (∀ x, 0 ≤ F x) →
    Real.exp (-E) * (∫ z, F z ∂(rowLaw B ν).toMeasure.prod
      ((rowLaw B ν).toMeasure.prod (rowLaw B ν).toMeasure)) ≤
    ∫ σ, F (rowAt k B a σ,rowAt k B b σ,rowAt k B c σ) ∂μ.toMeasure

namespace Rows

variable (R : Rows μ k B a b c)

theorem pair_eq (F : C(Pattern N B × Pattern N B,ℝ)) :
    (∫ σ, F (rowAt k B a σ,rowAt k B c σ) ∂μ.toMeasure) =
      ∫ z, F z * R.pair z ∂(reference N B).prod (reference N B) :=
  (R.integral_pair F).trans (integral_prod _ ((F.continuous.mul
    R.pair.continuous).integrable_of_hasCompactSupport (.of_compactSpace _))).symm

theorem triple_eq (F : C(Pattern N B × Pattern N B × Pattern N B,ℝ)) :
    (∫ σ, F (rowAt k B a σ,rowAt k B b σ,rowAt k B c σ) ∂μ.toMeasure) =
      ∫ z, F z * R.triple z ∂(reference N B).prod ((reference N B).prod (reference N B)) := by
  have hc : Continuous (fun z => F z * R.triple z) := F.continuous.mul R.triple.continuous
  rw [R.integral_triple,integral_prod _ (hc.integrable_of_hasCompactSupport (.of_compactSpace _))]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  exact (integral_prod _ ((hc.comp
    (continuous_const (y := x) |>.prodMk continuous_id)).integrable_of_hasCompactSupport
      (.of_compactSpace _))).symm

theorem pair_le (Q : RowDensity B ν) (hu : PairUpper k B a c μ ν E) :
    ∀ᵐ z ∂(reference N B).prod (reference N B),
      R.pair z ≤ Real.exp E * (Q.q z.1 * Q.q z.2) := by
  refine ae_le_of_tests
    (R.pair.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
    ((integrable_pair_density Q.integrable).const_mul (Real.exp E)) (fun F hf => ?_)
  have he := hu F hf
  rw [R.pair_eq,integral_pair_density Q.integrable Q.integral,← integral_const_mul] at he
  simpa only [mul_left_comm (Real.exp E)] using he

theorem triple_ge (Q : RowDensity B ν) (hl : TripleLower k B a b c μ ν E) :
    ∀ᵐ z ∂(reference N B).prod ((reference N B).prod (reference N B)),
      Real.exp (-E) * (Q.q z.1 * Q.q z.2.1 * Q.q z.2.2) ≤ R.triple z := by
  refine ae_le_of_tests ((integrable_triple_density Q.integrable).const_mul (Real.exp (-E)))
    (R.triple.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)) (fun F hf => ?_)
  have he := hl F hf
  rw [R.triple_eq,integral_triple_density Q.integrable Q.integral,← integral_const_mul] at he
  simpa only [mul_left_comm (Real.exp (-E))] using he

end Rows

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Separation
end
