module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Regime.Definition
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Repair.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Closure.Input
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transfer.Replace

/-! The finite-volume error terms in the quarter-turn estimate, with the volume and edge counts kept explicit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Pay

open Regime (b C R L)
open Five.Closure (p slack scale)
open Five.Exchange (Cost)

def err (t : ℝ) := 4608 * t ^ (0.00015:ℝ)

/-- The integrated control of the two-sided drift, with a mesh tolerance of one `t` per site. -/
def work (β D t n S g : ℝ) :=
  (2:ℝ)^36 * (g + D*n*t^2 + (D*n + S) * t / Real.sqrt (b t) +
    S * Real.exp (-(1/(2 * Real.sqrt (b t)))) +
    b t * 16 * Excess.η (b t) (R β t) * (1 + C β t) * S + n*t)

/-- Unscaled angular payment, including the part from the small-radius and large-current events. -/
def rest (β D W P t n S g : ℝ) :=
  4 * (2 * D + W) * t ^ (0.5005:ℝ) * n +
    8 * ((2:ℝ)^30 * P *
      (C β t * (2 / L t * (g + D * t ^ 2 * n +
        S * Real.exp (-(L t * (1/(2 * b t)) / 192)))) +
        S * (C β t)^2 * Word.floorSize t / b t))

def turn (β D W P t n S g g' : ℝ) :=
  Real.pi / 2 * (err t * (2 / b t) * work β D t n S g + rest β D W P t n S g')

def start (N : ℕ+) (β t s S : ℝ) :=
  Repair.constant N β * Damage.scale (C β t) s * Real.sqrt (t^60) * S

def fee {N : ℕ+} {β : ℝ} (A : Cost N (6*β)) (D t s n S M : ℝ) (l : ℕ) :=
  p * (4^l * start N β t s S + D * n * t^2) + Five.Transfer.extra A t * 2 * (M * t^60)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Pay
end
