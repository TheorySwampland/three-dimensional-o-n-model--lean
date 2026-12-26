module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify.Exception
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Clip
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Energy
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Entropy
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Truncation

/-! Cost, entropy and regularity inputs for conditional transport at every observation scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Passage

open MeasureTheory Set
open Split (Box avg plus minus law base)
open Heat (truncated weightedLoss)
open Coordinate (clip)
open Transport (IsPlan IsOptimal cost point energy Regular volumeDensity)
open Amplify (bad edge)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {u v : E → V} {J s₀ : E → ℝ} {D t b h Y : ℝ}
  {d : V → ℝ} {π : Measure ((V → ℝ) × (V → ℝ))}

/-- A conditional optimal plan at the original, small twist.
The nonnegative number Y pays all average errors before the observations are combined. -/
structure Ready (u v : E → V) (J s₀ : E → ℝ) (d : V → ℝ) (D t b h Y : ℝ)
    (π : Measure ((V → ℝ) × (V → ℝ))) : Prop where
  net : Network u v J D
  box : Box d
  pos : 0 < t
  small : t ≤ 1/2
  lower : t ≤ b
  upper : b ≤ 1
  cut : 0 < h
  width : h ≤ b
  floor : t * Fintype.card V ≤ Y
  opt : IsOptimal (law d (plus u v J s₀ d)) (law d (minus u v J s₀ d)) (cost (truncated h)) π
  order : ∀ᵐ z ∂π, z.2 ≤ z.1
  regular : Regular (Icc 0 d) (truncated h) π
  trial : (∫ z, cost (truncated h) z ∂π) ≤ h^2 * Y
  count : (∫ z, ((bad h z).card:ℝ) ∂π) ≤ Y
  near : (∫ z, edge b d z ∂π) ≤ Y
  entropy : ∀ s ∈ Ioo (0:ℝ) 1,
    let ρ := π.map (point s)
    let m := Split.density d (base u v J d)
    ρ ≪ volume ∧ (∀ᵐ x ∂ρ, x ∈ Icc 0 d) ∧
      Integrable (fun x => Real.log (volumeDensity ρ x / m x)) ρ ∧
      (∫ x, Real.log (volumeDensity ρ x / m x) ∂ρ) ≤ D*t^2*Fintype.card V + s*(1-s)*Y
  curve : IntervalIntegrable (energy (truncated h) π) volume 0 1 ∧
    (∫ s in (0:ℝ)..1, energy (truncated h) π s) ≤ Y
  thermal : ∀ σ : ℝ, 0 < σ →
    (∫ s in (0:ℝ)..1, weightedLoss π (clip b ∘ d) (truncated h) σ s) ≤ σ^2 * Y

theorem Ready.nonneg (p : Ready u v J s₀ d D t b h Y π) : 0 ≤ Y :=
  (mul_nonneg p.pos.le (Nat.cast_nonneg _)).trans p.floor

theorem Ready.prob (p : Ready u v J s₀ d D t b h Y π) : IsProbabilityMeasure π := by
  have := (Split.plus_weight u v p.net.strength s₀ d).prob p.box
  exact p.opt.toIsPlan.probability

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Passage
end
