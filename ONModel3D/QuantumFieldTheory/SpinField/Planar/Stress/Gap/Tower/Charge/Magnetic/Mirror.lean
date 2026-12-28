module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Mirror.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Mirror.Limit

/-!
# Spectator approximation for the local Ward identity

The exterior observable only needs a finite degree on the chosen
subsequence. Its reflected source is used for a bound and need
not be an additional label of the joint kernel.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff
namespace Tower.Charge.Magnetic.Mirror

open scoped RealInnerProductSpace

variable {ι : Type} {ρ : ℝ} {σ : Fin 2 → ι} {τ : Fin 3 × Fin 3 → ι}
    {H : PointSource.Collection ι}

open QFTInfra.LatticeMaximalCorrelation (axisReflection Normal translate IsLocalL2)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ → ℕ}
    {Y : ι → PointSource n} {m k : ℕ} {d : ι → ℝ}

variable {S : LatticeFamily} {z : Spacing → Spacing} {μ : FieldLaw 2}
    {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)} {K : Kernel 2}
    {Δ b C : ℝ} {R : ℕ → ℕ+}

theorem rich (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hs : Shell.Visitor.Schedule Δ b z (mesh ∘ n) R C)
    (hd : ∀ i, (Y i).Degree (d i)) (hj : PointSource.Joint ν Y H)
    (hσ : ∀ i, (Y (σ i)).X = (PointSource.spin z n i).X)
    (hτ : ∀ s, (Y (τ s)).X = (PointSource.stress hn hs (Insertion.pair s)).X)
    (hk : Known H σ τ (Multiple.kernel ν z Δ b)) :
    Rich H σ τ := by
  intro ρ w ε he
  have hc : Character Y σ τ := fun {_} ha => character hn hs hσ hτ ha
  let g := Grid.positive hν hn hj hc ρ
  exact g.approximate (Basis.generated g hk hν hS h ht) w
    (Grid.row_bound hν ht hn hd hj hc w) he

end Tower.Charge.Magnetic.Mirror
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
