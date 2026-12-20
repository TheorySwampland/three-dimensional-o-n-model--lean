module

public import ONModel3D.StatisticalMechanics.Prism.Volume
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic

/-! The binary experiment of center-kernel/latent.md, lines 3–27.
The two laws have equal prior probabilities. Integrals with respect to
their sum have mass two. The TV convention is the largest event gap,
half the total variation norm used by Mathlib. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterKernel

open Filter
open scoped Topology

open MeasureTheory PhaseDiagram
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ} {B D S U V Γ : Finset Site}
    {μ ν ρ : ProbabilityMeasure (SpinConfiguration N)}

def read (D : Finset Site) (σ : SpinConfiguration N) : Pattern N D :=
  fun i => σ i.val

theorem continuous_read (D : Finset Site) :
    Continuous (read (N := N) D) := continuous_pi fun i => continuous_apply i.val

def windowTV (D : Finset Site) (μ ν : ProbabilityMeasure (SpinConfiguration N)) : ℝ :=
  tvDist (μ.toMeasure.map (read D)) (ν.toMeasure.map (read D)) / 2

def mass (μ ν : ProbabilityMeasure (SpinConfiguration N)) : Measure (SpinConfiguration N) :=
  μ.toMeasure + ν.toMeasure

instance massFinite (μ ν : ProbabilityMeasure (SpinConfiguration N)) :
    IsFiniteMeasure (mass μ ν) := by unfold mass; infer_instance

theorem mass_univ (μ ν : ProbabilityMeasure (SpinConfiguration N)) :
    (mass μ ν).real Set.univ = 2 := by
  simp [mass,Measure.real,one_add_one_eq_two]

def score (μ ν : ProbabilityMeasure (SpinConfiguration N)) (r : SpinConfiguration N → ℝ) :=
  ∫ σ, (r σ)^2 ∂mass μ ν

/-- The signed posterior of the latent binary label. -/
structure Posterior (D : Finset Site) (μ ν : ProbabilityMeasure (SpinConfiguration N))
    (r : SpinConfiguration N → ℝ) : Prop where
  continuous : Continuous r
  depends : DependsOn r (D : Set Site)
  bound : ∀ σ, |r σ| ≤ 1
  test : ∀ F : SpinConfiguration N → ℝ, Continuous F → DependsOn F (D : Set Site) →
    (∫ σ, F σ ∂μ.toMeasure) - (∫ σ, F σ ∂ν.toMeasure) =
      ∫ σ, F σ * r σ ∂mass μ ν

end QFTModel.ONModel3D.StatisticalMechanics.CenterKernel
end
