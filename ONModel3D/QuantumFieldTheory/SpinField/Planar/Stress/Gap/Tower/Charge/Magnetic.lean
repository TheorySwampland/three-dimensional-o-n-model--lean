module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Calibrated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Realize.Physical

/-! The local charge laws for a single joint limit of a matched source
family. Both the visible and arbitrary additional labels are kept. -/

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

/-- The schedule and the lattice realizations of the magnetic and tensor
labels give all three local charge identities in the same joint limit. -/
theorem laws (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (ht : Current.BoundedTwist) (hB : B ≠ 0) (hl : Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 B))
    {R : ℕ → ℕ+} {C : ℝ} {d : ι → ℝ}
    (hn : Tendsto n atTop atTop)
    (hs : Shell.Visitor.Schedule Δ B z (mesh ∘ n) R C)
    (hm : Matched ν z Δ B n R)
    (hd : ∀ i, (Y i).Degree (d i)) (hj : PointSource.Joint ν Y H)
    (hσ : ∀ i, (Y (σ i)).X = (PointSource.spin z n i).X)
    (hτ : ∀ s, (Y (τ s)).X = (PointSource.stress hn hs (Insertion.pair s)).X) :
    Empty H τ ∧ Magnetic H τ σ Δ ∧ StressLaw H τ := by
  have hk : Known H σ τ (Multiple.kernel ν z Δ B) :=
    realize hν hS h ht hn hs hm hj hσ hτ
  have hr : Mirror.Rich H σ τ :=
    Mirror.rich hν hS h ht hn hs hd hj hσ hτ hk
  exact hk.laws hν hS h ht hB hl hj hn hr

end Tower.Charge.Magnetic

end Fixed.Gap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
