module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Average.Iteration

/-! Common bounds for all subblocks at the prescribed order. The
field-to-field functional is controlled only at positive orders. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak

open StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.Susceptibility.Average (Rotor)
open NonGaussian (betaChi)
open NonGaussian.Relative (block duration)
open NonGaussian.Relative.Weak (State)
open Scaling.Thermal.Length.Weak (level)
open Time.Average (moment spaced)
open Twist.Row

variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]

def Control (R : Rotor V E) (P : Site → V) (A : Finset Site) (N m : ℕ)
    (ρ f θ U : ℝ) : Prop :=
  ∀ s ≤ N, ∀ o : Site, block o s ⊆ A →
    (∀ y ∈ A, ∀ k ≤ m, moment (Mark.fromSite R (P y)) P (block o s) k ≤
      f * (U * duration (XY.freeState betaChi) ρ s)^k) ∧
    (∀ k, 0 < k → k ≤ m → moment (Trail.expectation R) P (block o s) k ≤
      θ * (U * duration (XY.freeState betaChi) ρ s)^k)

/-- The first field-to-field moment and the separated part of both
top moments, at the same trial constant as in `Control`. -/
abbrev Reduced (R : Rotor V E) (P : Site → V) (A : Finset Site) (N m n j : ℕ)
    (ρ f θ U a : ℝ) : Prop :=
  ∀ s ≤ N, ∀ o : Site, block o s ⊆ A →
    moment (Trail.expectation R) P (block o s) 1 ≤
      θ * (U * duration (XY.freeState betaChi) ρ s / 4) ∧
    ∀ l ≥ j, s = n+(l+1) → ∀ y ∈ A,
      spaced (Mark.fromSite R (P y)) P (block o s) m (2^l) y ≤
        a * f * (U * duration (XY.freeState betaChi) ρ s)^m ∧
      spaced (Trail.expectation R) P (block o s) m (2^l) y ≤
        a * θ * (U * duration (XY.freeState betaChi) ρ s)^m

/-- The separation threshold precedes the requested reduction factor.
The approximation tolerance may depend on the largest scale. -/
def Improves (ρ : ℝ) (m n : ℕ) : Prop :=
  ∃ j : ℕ, ∀ a : ℝ, 0 < a → ∃ θ ε U₀ : ℝ, 0 < θ ∧ 0 < ε ∧ 1 ≤ U₀ ∧
    ∀ N : ℕ, ∃ δ : ℝ, 0 < δ ∧
    ∀ {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
      (R : Rotor V E) (P : Site → V) (A : Finset Site) (f : ℝ),
      0 < f → f ≤ ε * level betaChi (2^N) →
      Retain.Weak.Interior (XY.freeState betaChi) (State.ofGraph R.base 1 P) A δ →
      (∀ y ∈ A, R.moment (P y) 1 ≤ f) →
      ∀ U ≥ U₀, Control R P A N m ρ f θ U → Reduced R P A N m n j ρ f θ U a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak
