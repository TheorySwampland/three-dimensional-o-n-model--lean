module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Laws
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Tensor

/-! The mixed kernel fixed by the four-point shear supplies the local
tensor law. Only the reflection approximation of the spectators remains. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology ContDiff

namespace Fixed.Gap

open NonGaussian Scaling QFTInfra.CFT
open Critical.Interaction hiding radius
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open WardFlux.Single (Killing localAction)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ → ℕ}
  {ι : Type} {Y : ι → PointSource n} {H : PointSource.Collection ι}
  {σ : Fin 2 → ι} {τ : Fin 3 × Fin 3 → ι}
  {m k : ℕ} {x p : Point 2} {y : Config 2 m} {l : Fin m → ι}
  {V : Point 2 → Point 2} {g : Point 2 → ℝ} {r ρ Δ : ℝ}
  {G : ScalarStressKernel 2 (Fin 2)}

namespace Tower.Charge.Magnetic

open QFTInfra.Field.CorrelationFunction

variable {S : LatticeFamily} {z : Spacing → Spacing} {μ : FieldLaw 2}
    {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {B : ℝ}

theorem Known.laws (hk : Known H σ τ (Multiple.kernel ν z Δ B))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hB : B ≠ 0) (hl : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B))
    (hj : PointSource.Joint ν Y H) (hn : Tendsto n atTop atTop)
    (hr : Mirror.Rich H σ τ) :
    Empty H τ ∧ Magnetic H τ σ Δ ∧ StressLaw H τ :=
  hk.laws_of_tensor hν hS h ht hB hl hj hn hr
    (WardFlux.StressAction.tensor_law hν hS h ht hB hl)

end Tower.Charge.Magnetic

end Fixed.Gap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
