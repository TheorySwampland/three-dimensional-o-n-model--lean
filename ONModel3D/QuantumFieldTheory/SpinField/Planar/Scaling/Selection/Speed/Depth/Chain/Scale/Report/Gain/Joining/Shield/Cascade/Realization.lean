module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Strip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Definition

/-! A common lattice realization retains one fixed mirror per prefix, each single mean, and the full joint expectation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade

open Critical NonGaussian Filter MeasureTheory
open Letter.Packet.Field.Annulus (region beyond)
open Recovery.Strong.Magnetic (info)
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2
local notation "Φ" => Field 2

open Stress.Fixed Stress.Fixed.Construction
open Gap.Compact (ApartAt)
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)

variable {T : ℝ} {ν : ProbabilityMeasure Ω} {μ : FieldLaw 2} {m : ℕ}

structure Realization (ν : ProbabilityMeasure Ω) (μ : FieldLaw 2) (a : Strip T) where
  scale : ℕ → ℕ → ℕ
  probe : ℕ → ℕ → Observable
  large : ∀ j, j < a.count → Tendsto (fun k => scale k j) atTop atTop
  growth : ∀ j, j+1 < a.count →
    ∀ᶠ k in atTop, T * (scale k j : ℝ) ≤ 2 * scale k (j+1)
  localize : ∀ j, j < a.count → ∀ᶠ k in atTop,
    IsBoundedObservable (probe k j) ∧ DependsOn (probe k j) (box (scale k j) : Set Site) ∧
    ∀ σ, probe k j σ ∈ Set.Icc (0:ℝ) 1
  mean : ∀ j, j < a.count → Tendsto (fun k => ∫ σ, probe k j σ ∂ν.toMeasure)
    atTop (𝓝 (∫ ω, a.test j ω ∂μ.toMeasure))
  reflected : ∀ j, j < a.count → ∃ θ : Φ → Φ, Mirror μ (a.radius j) θ ∧
    Tendsto (fun k => ∫ σ, history (probe k) j σ *
      history (probe k) j (σ ∘ axisReflection 2 (2 * (2 * scale k j : ℕ))) ∂ν.toMeasure)
      atTop (𝓝 (∫ ω, history a.test j ω * history a.test j (θ ω) ∂μ.toMeasure))

structure Joint (ν : ProbabilityMeasure Ω) (μ : FieldLaw 2) (a : Fin m → Strip T) (value : ℝ) where
  view : ∀ i, Realization ν μ (a i)
  center : ℕ → Fin m → Site
  apart : ∀ᶠ k in atTop, ApartAt (center k) (fun i => (view i).scale k ((a i).count-1))
  limit : Tendsto (fun k => Transfer.productWord ν
    (fun i => history ((view i).probe k) ((a i).count-1)) (center k)) atTop (𝓝 value)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade
end
