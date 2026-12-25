module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Definition

/-! The lattice input of the strong prediction at single outer points,
arrival/flux.md (1): a function of the size of the Newton kernel whose lattice Laplacian is
small against the inverse cube of the radius and which vanishes against the Laplace window
at one scale is small at every point of that scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Near

open Infrared (step)
open Radial (rad lap)
open Ratio (wave)

/-- A function with the decay of the Newton kernel outside a small box, almost harmonic there
and with vanishing reading by the window at scale `2 ^ n`, is `o(2 ^ (-n))` at that scale. -/
def Analytic : Prop :=
  ∀ a b ε : ℝ, 0 < a → 0 < ε → ∃ η : ℝ, 0 < η ∧ ∃ M m₀ : ℕ, ∀ p ≥ m₀, ∀ n ≥ p + M,
    ∀ g : Site → ℝ,
      (∀ x, 2 ^ p ≤ rad x → |g x| ≤ 1 / rad x) →
      (∀ x k, 2 ^ p ≤ rad x → |g (x + step k) - g x| ≤ 1 / (rad x : ℝ) ^ 2) →
      (∀ x, 2 ^ p ≤ rad x → |lap g x| ≤ η / (rad x : ℝ) ^ 3) →
      (wave n).sum (fun x c => c * g x) = 0 →
      ∀ y : Site, a * 2 ^ n ≤ rad y → rad y ≤ b * 2 ^ n → |g y| ≤ ε / 2 ^ n

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Near
end
