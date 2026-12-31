module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Variable.Sharp.Signal

/-! The support, normalization and historical bounds for a moving local
reading. All fixed smaller radii refer to the same ultrafilter. Only the
truncated inner predictions need a uniform second-moment approximation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Compact

open Filter QuantumFieldTheory.SpinField
open Critical Planar.Scaling Thermal
open Bond (State Observable width)
open Bond.Single.History.Moment (DX)
open Bond.Single.Barrier.Compact (Approximation)
open Uniqueness.Rank.Radial.Wall.Read.Sharp (index)
open Uniqueness.Rank.Radial.Wall.Read.Word.Variable.Sharp (signal)

structure Input (ν : State) (p : Ultrafilter ℕ) (u r : ℕ → ℕ)
    (X : ℕ → Observable) (ρ M : ℝ) : Prop where
  positive : 0 < M
  late : Tendsto r (p : Filter ℕ) atTop
  small : ∀ L : ℕ, ∀ᶠ i in p, L*r i ≤ u i
  localize : ∀ᶠ i in p, DependsOn (X i) (box (r i) : Set Site)
  norm_pos : ∀ᶠ i in p, 0 < DX ν (X i) (width 1 (u i))
  relative : ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ᶠ i in p,
    DX ν (X i) (width a (u i)) / DX ν (X i) (width 1 (u i)) ≤ M * a^(-ρ)
  approximate : ∀ {t : Spacing}, t.val ≤ 1 →
    Approximation ν (fun i => index t (u i)) p (fun i => signal ν t (u i) (X i))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Compact
end
