module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Passage.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify.Cost

/-! Bounds at one interior time for the first reading, each dyadic increment and the last prediction. -/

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

variable {L K M s σ : ℝ} {R : ℕ} {y : E → ℝ}

/-- Conditional moments for the two amplified tests. -/
def logTest (u v : E → V) (J y : E → ℝ) (d : V → ℝ) (L : ℝ) :=
  Real.log (∫ x, Real.exp (Amplify.price u v J y d L x) ∂law d (base u v J d))

/-- Parameters held fixed across the observation scales at one position. -/
structure Setting (u v : E → V) (J s₀ : E → ℝ) (d : V → ℝ) (D t b h Y : ℝ)
    (π : Measure ((V → ℝ) × (V → ℝ))) (y : E → ℝ) (CL L K M s : ℝ) (R : ℕ) : Prop
    extends Ready u v J s₀ d D t b h Y π where
  time : s ∈ Icc t (1-t)
  level : 1 ≤ K
  exp_le : Real.exp (-K) ≤ t
  penalty : 0 ≤ L
  limit : L ≤ CL * (1+K)
  posR : 0 < R
  amp : Real.sqrt (2 * (R:ℝ) + 1) * (2*h) ≤ b
  gain : 0 ≤ M
  first : logTest u v J y d L ≤ M + t * Fintype.card V
  second : logTest u v J (fun e => 2*y e) d L ≤ M + t * Fintype.card V

def work (u v : E → V) (J y : E → ℝ) (d : V → ℝ) (b h : ℝ)
    (π : Measure ((V → ℝ) × (V → ℝ))) (s : ℝ) :=
  ∫ z, Amplify.via u v J y b d h (truncated h) s z ∂π

def price (u v : E → V) (J y : E → ℝ) (d : V → ℝ) (L : ℝ)
    (π : Measure ((V → ℝ) × (V → ℝ))) (s : ℝ) :=
  ∫ w, Amplify.price u v J (fun e => 2*y e) d L w ∂π.map (point s)

def loss (π : Measure ((V → ℝ) × (V → ℝ))) (d : V → ℝ) (b h s σ : ℝ) :=
  weightedLoss π (clip b ∘ d) (truncated h) σ s

structure Response (C D t b h Y L K M s : ℝ) (R n : ℕ)
    (X W H : ℝ) (Z f : ℝ → ℝ) : Prop where
  nonneg : 0 ≤ X
  pred : ∀ σ : ℝ, 0 < σ → 0 ≤ f σ
  price : W ≤ M + t*n + (D*t^2*n + s*(1-s)*Y)
  start : √(R:ℝ) * f 1 - X ≤ C * (M + R * (1+K)^2 * (Y + H + Y))
  step : ∀ σ : ℝ, 0 < σ → σ ≤ 1/2 →
    √(R:ℝ) * (f σ - f (2*σ)) - 4*(X + f σ + f (2*σ)) ≤
      C * (M + R * (1+K)^2 * (Y + H + (Z σ + Z (2*σ)) / σ^2))
  fine : ∀ σ ρ : ℝ, 0 < σ → 0 < ρ →
    X - f σ ≤ K/b * (ρ*n + ρ⁻¹*Z σ) +
      4*h/b * (W + L*Y + Real.exp (Angular.price D 3)*n*Real.exp (-K))

/-- One set of constants for all graph sizes and all noise levels. -/
def Prediction (D CL C : ℝ) : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {u v : E → V} {J s₀ : E → ℝ} {d : V → ℝ} {t b h Y : ℝ}
    {π : Measure ((V → ℝ) × (V → ℝ))} {y : E → ℝ} {L K M s : ℝ} {R : ℕ},
    Setting u v J s₀ d D t b h Y π y CL L K M s R →
    ∃ f, Response C D t b h Y L K M s R (Fintype.card V)
      (work u v J y d b h π s) (price u v J y d L π s)
      (energy (truncated h) π s) (loss π d b h s) f

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Passage
end
