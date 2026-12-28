module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Limit

/-! The compact single-stress limit for the magnetic scaling kernel.
Neither a bound on the stress nor the existence of other stress
insertions enters the argument. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter Stress.Geometry Matrix
open scoped Topology ContDiff RealInnerProductSpace

namespace Shear

open Insertion.Radial (Space Good state state_smooth inner_state spin conformal_spin)
open Angle (Regular Isotropic Antipodal)
open Insertion

variable {G : ScalarStressKernel 2 (Fin 2)} {K : Kernel 2} {Δ r : ℝ}

open MeasureTheory Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open Radial (profile)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {n : ℕ}

theorem profile_of_scaling (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hs : IsConformalScalingLimit ν S z μ M W K Δ)
    (hc : G.IsConformal (fun _ => Δ))
    (hm : ∀ (l : Fin 4 → Fin 2) (x : Config 2 4),
      Function.Injective x → G 4 (.inl ∘ l) x = K 4 l x)
    (A : Tensor) (B : ℝ) :
    ∃ c : ℝ, Tendsto (profile G Δ B A A) (𝓝[>] 0) (𝓝 c) :=
  profile_limit hc hm (square_subpower hν hS hs) A B

theorem uniform_single_of_scaling (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hs : IsConformalScalingLimit ν S z μ M W K Δ) (A : Tensor) (B : ℝ) (l : Fin n → Fin 2)
    {L : Set (Point 2 × Config 2 n)} (hL : IsCompact L)
    (hd : ∀ p ∈ L, Function.Injective (Fin.cons p.1 p.2)) :
    TendstoUniformlyOn (fun t (p : Point 2 × Config 2 n) =>
      splitStress (magneticExtension K) Δ B t A p.1 (.inl ∘ l) p.2)
      (single K Δ B A l) (𝓝[>] 0) L :=
  uniform_single hν hS hs (square_subpower hν hS hs) A B l hL hd

theorem single_of_scaling (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hs : IsConformalScalingLimit ν S z μ M W K Δ) (A : Tensor) (B : ℝ) (l : Fin n → Fin 2)
    {p : Point 2 × Config 2 n} (hd : Function.Injective (Fin.cons p.1 p.2)) :
    Tendsto (fun t => splitStress (magneticExtension K) Δ B t A p.1 (.inl ∘ l) p.2)
      (𝓝[>] 0) (𝓝 (single K Δ B A l p)) :=
  tendsto_single hν hS hs (square_subpower hν hS hs) A B l hd

end Shear

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
