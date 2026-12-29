module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Bit.Frozen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Weight.Layer

/-! One uniform finite-volume bound for every bit, including the exterior of a cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Tail

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy
open NonGaussian (betaChi)
open Weight (price factor)

def Bound (μ : ProbabilityMeasure (Bit → Bool)) (β : ℝ) : Prop :=
  ∀ (i : Bit) (U : Finset Bit), finiteEntropy μ U {i} ≤ 4 * price β i.2

variable {μ : ProbabilityMeasure (Bit → Bool)} {β : ℝ}

theorem Bound.region (h : Bound μ β) (i : Bit) :
    regionEntropy μ {i} ≤ 4 * price β i.2 :=
  le_of_tendsto (tendsto_finiteEntropy μ {i}) (.of_forall (h i))

theorem sampled (n : ℕ) : Bound (data (sample n)) betaChi := by
  intro i U
  by_cases hi : i.1 ∈ layer n
  · exact (Weight.sample_pair n i hi).finite (Weight.price_nonneg _ _) _
  have he : ∀ᵐ z ∂(data (sample n)).toMeasure, z i = word StatisticalMechanics.PhaseDiagram.XY.aligned i :=
    (Weight.outside n).mono fun _ hz => hz i hi
  exact (Bit.frozen he U).trans (mul_nonneg (by norm_num) (Weight.price_nonneg _ _))

theorem free {ν : Weight.State} (hν : IsFreeBoundaryState β ν) :
    Bound (data ν) β :=
  fun i U => (Weight.free_pair hν i).finite (Weight.price_nonneg _ _) U

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Tail
end
