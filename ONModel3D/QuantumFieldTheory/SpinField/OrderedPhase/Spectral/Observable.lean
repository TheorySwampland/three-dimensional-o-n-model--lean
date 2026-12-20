module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.DiagonalFrame

/-! Normalized stationary two-point functions of real one-site observables.
The observable may be centered in a magnetized state. No symmetry of
the law in the internal spin coordinates is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

namespace Spectral

open Critical
open UnitAddTorus
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (HankelPositive)

variable {N : ℕ+}

def corr (ν : ProbabilityMeasure (SpinConfiguration N)) (A : C(Spin N,ℝ)) (x : Site) : ℝ :=
  ∫ σ, A (σ 0) * A (σ x) ∂ν.toMeasure

structure Normalized (ν : ProbabilityMeasure (SpinConfiguration N)) (A : C(Spin N,ℝ)) : Prop where
  mean : (∫ σ, A (σ 0) ∂ν.toMeasure) = 0
  square : (∫ σ, A (σ 0)^2 ∂ν.toMeasure) = 1

def layer (G : Site → ℝ) (v : Site) {I : Type} [Fintype I] (u : I → Site)
    (c : I → ℝ) (n : ℕ) : ℝ :=
  ∑ i, ∑ j, c i * c j * G (n • v + (u i - u j))

structure Frame (G : Site → ℝ) (u : Fin 2 → Site) (v : Site) : Prop where
  nonzero : v ≠ 0
  hankel : ∀ (I : Type) [Fintype I] (z : I → Fin 2 → ℤ) (c : I → ℝ),
    HankelPositive (layer G v (transverseSite u ∘ z) c)
  symmetry : ∀ (n : ℕ) (x y : Fin 2 → ℤ),
    G (n • v + (transverseSite u x - transverseSite u y)) =
      G (n • v + (transverseSite u y - transverseSite u x))

def Represents (G : Site → ℝ) (ρ : ProbabilityMeasure FrequencyTorus) : Prop :=
  ∀ z : Site, (∫ p, mFourier z p ∂ρ.toMeasure) = (G z : ℂ)

structure RegularInput (G : Site → ℝ) (ρ : ProbabilityMeasure FrequencyTorus) : Prop where
  modes : Represents G ρ
  decay : Tendsto G cofinite (𝓝 0)
  axis : ∀ i : Fin 3, Frame G (axisTransverse i) (Pi.single i 1)
  diagonal : ∀ e : Equiv.Perm (Fin 3), Frame G (diagonalTransverse e) (diagonalNormal e)

end Spectral

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
