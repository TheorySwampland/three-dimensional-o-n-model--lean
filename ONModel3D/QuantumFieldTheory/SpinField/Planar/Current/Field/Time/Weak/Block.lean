module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark.Law

/-! The dyadic first moment for a physical field path. The starting
site may lie outside the observed block, in the same intact set. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak

open StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.Susceptibility.Average (Rotor)
open NonGaussian (betaChi)
open NonGaussian.Relative (block duration)
open NonGaussian.Relative.Weak (State)
open Scaling.Thermal.Length.Weak (level)
open Twist.Row

def BlockAverage (ρ : ℝ) : Prop :=
  ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ N : ℕ, ∃ δ : ℝ, 0 < δ ∧
    ∀ {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
      (R : Rotor V E) (P : Site → V) (A : Finset Site) (f : ℝ),
      0 < f → f ≤ ε * level betaChi (2^N) →
      Retain.Weak.Interior (XY.freeState betaChi) (State.ofGraph R.base 1 P) A δ →
      (∀ y ∈ A, R.moment (P y) 1 ≤ f) →
      ∀ y ∈ A, ∀ o : Site, block o N ⊆ A →
        (∑ z ∈ block o N, Mark.fromSite R (P y) (Trail.time (P z))) ≤
          C * f * duration (XY.freeState betaChi) ρ N

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak
