module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Bayes

/-! Two scalar Gaussian tables with one common hidden state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory Filter ProbabilityTheory
open StatisticalMechanics.FixedCenter.Five
open scoped Topology

namespace Precision

variable {Ω K I J : Type} [MeasurableSpace Ω] [Fintype K] [Fintype I] [Fintype J]

abbrev Sample (Ω K : Type) := Ω × (K → ℝ)

def signal (S : K → Ω → ℝ) (ω : Ω) (i : K) : ℝ := S i ω

def report (S : K → Ω → ℝ) : Sample Ω K → K → ℝ := Heat.read (signal S) 1

def mean (μ : ProbabilityMeasure Ω) (S : K → Ω → ℝ) (X : Ω → ℝ) (p : Sample Ω K) : ℝ :=
  ∫ ω, X ω ∂Heat.post μ.toMeasure (signal S) 1 (report S p)

def cov (μ : ProbabilityMeasure Ω) (S : K → Ω → ℝ) (X Y : Ω → ℝ) (p : Sample Ω K) : ℝ :=
  mean μ S (X * Y) p - mean μ S X p * mean μ S Y p

def cross (μ : ProbabilityMeasure Ω) (S : K → Ω → ℝ) (X Y : Ω → ℝ) : ℝ :=
  ∫ p, cov μ S X Y p ^ 2 ∂μ.toMeasure.prod (Heat.noise K)

def scale (A : I → Ω → ℝ) (h : ℝ) (i : I) (ω : Ω) : ℝ := Real.sqrt h * A i ω

def two (A : I → Ω → ℝ) (B : J → Ω → ℝ) (h k : ℝ) : I ⊕ J → Ω → ℝ :=
  Sum.elim (scale A h) (scale B k)

def total (μ : ProbabilityMeasure Ω) (A : I → Ω → ℝ) (B : J → Ω → ℝ) (h k : ℝ) : ℝ :=
  ∑ i, ∑ j, cross μ (two A B h k) (A i) (B j)

/-- Log of the joint output density divided by the two marginal densities. -/
def infoDensity (μ : ProbabilityMeasure Ω) (A : I → Ω → ℝ) (B : J → Ω → ℝ)
    (h k : ℝ) (y : I ⊕ J → ℝ) : ℝ :=
  Real.log (Heat.density μ.toMeasure (signal (two A B h k)) 1 y /
    (Heat.density μ.toMeasure (signal (scale A h)) 1 (y ∘ Sum.inl) *
      Heat.density μ.toMeasure (signal (scale B k)) 1 (y ∘ Sum.inr)))

def information (μ : ProbabilityMeasure Ω) (A : I → Ω → ℝ) (B : J → Ω → ℝ) (h k : ℝ) : ℝ :=
  ∫ p, infoDensity μ A B h k (report (two A B h k) p)
    ∂μ.toMeasure.prod (Heat.noise (I ⊕ J))

end Precision

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
