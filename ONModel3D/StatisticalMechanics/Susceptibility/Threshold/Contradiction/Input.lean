module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Identity
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction.Calibration
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Step.Drift

/-! Original lattice rows at a common temperature. The peak and the
detector are chosen before the four separated limits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Contradiction

open Filter PhaseDiagram Synchronous Projection Determinant Direction
open Decay.Tensor (corner)

/-- `X` is the unnormalized local reading. Only its translated normalized
version enters the frame. The denominator in `Signal` and `Calibrated`
is the same entry of the frame. -/
structure Input (β : ℝ) (F : ℕ → Frame) (s n J : ℕ → ℕ) (X : ℕ → Reading) (ρ B : ℝ) : Prop where
  nonneg : 0 ≤ ρ
  upper : ρ ≤ 95/32
  gap : B < (2:ℝ)^ρ
  grow : Tendsto s atTop atTop
  support : ∀ᶠ i in atTop, DependsOn (X i) (box (s i) : Set Site)
  centered : ∀ᶠ i in atTop, E (XY.freeState β) (X i) = 0 ∧ Positive (X i)
  initial : Initial β s X
  peak : Orbit.Peak (dyadic (XY.freeState β) s X) ((2:ℝ)^ρ) n
  move : ∀ᶠ i in atTop, ∀ y, (F i).X y = Line.moveBy (corner (mesh s n i) y)
    (insertion (XY.freeState β) s n X i)
  scale : Scale β F (mesh s n)
  drift : Step.Drift β F (mesh s n)
  signal : Signal β F (mesh s n) J B
  calibrated : Calibrated β F

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Contradiction
end
