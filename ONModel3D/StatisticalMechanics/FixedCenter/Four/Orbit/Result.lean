module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Orbit.Sum
import Mathlib.Tactic

/-! The integrated velocity budget bounds the average gain drop. A single
node in the second half therefore realizes the required quarter-turn comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Orbit

open MeasureTheory Finset Real Four.Stream
open Leaf (Side)

variable {N : ℕ+} {V E : Type} {m n : ℕ} {b C R Y A B : ℝ}

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : Graph N V E} {ν : Measure (World N V E (2*n))} {j : Fin (2*n)}

theorem sum_drop_le (u : E → ℝ) [IsProbabilityMeasure ν] (hn : 0 < n)
    (hν : ν ≪ G.law (2*n) (Ito.size b n)) (w : Difference.Window b (2*C) R)
    (hg : ∀ᵐ ω ∂ν, Label.Good C R ω) (hA : 0 ≤ A)
    (hY : ∀ θ ∈ Set.Icc (0:ℝ) (π/2), Ito.size b n * (∫ ω, Balance.total G u b ω ∂ν.map (Rotation.world G θ)) ≤ Y)
    (hr : ∀ θ ∈ Set.Icc (0:ℝ) (π/2), ∀ j ∈ Ito.later n,
      (∫ x, ∑ i, Rotation.rate G u (Ito.time b n j.val) x i ∂scene G θ ν j) ≤
        A * (∫ x, ∑ i, Difference.cost G u b (Ito.time b n j.val) x i ∂scene G θ ν j) + B) :
    (∑ j ∈ Ito.later n, drop G u b ν j) ≤ n * (π/2 * (A*2/b*Y+B)) := by
  rw [sum_drop_eq u hn hν w hg]
  refine (intervalIntegral.integral_mono_on pi_div_two_pos.le
    (integrable_sum u hn hν w hg) (intervalIntegrable_const (c := n * (A*2/b*Y+B)))
    (fun θ hθ => sum_velocity_le u hn w hg hA θ (hY θ hθ) (hr θ hθ))).trans_eq ?_
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  ring

theorem exists_drop_on (u : E → ℝ) [IsProbabilityMeasure ν] (hn : 0 < n)
    (hν : ν ≪ G.law (2*n) (Ito.size b n)) (w : Difference.Window b (2*C) R)
    (hg : ∀ᵐ ω ∂ν, Label.Good C R ω) (hA : 0 ≤ A)
    (hY : ∀ θ ∈ Set.Icc (0:ℝ) (π/2), Ito.size b n * (∫ ω, Balance.total G u b ω ∂ν.map (Rotation.world G θ)) ≤ Y)
    (hr : ∀ θ ∈ Set.Icc (0:ℝ) (π/2), ∀ j ∈ Ito.later n,
      (∫ x, ∑ i, Rotation.rate G u (Ito.time b n j.val) x i ∂scene G θ ν j) ≤
        A * (∫ x, ∑ i, Difference.cost G u b (Ito.time b n j.val) x i ∂scene G θ ν j) + B) :
    ∃ j ∈ Ito.later n, drop G u b ν j ≤ π/2 * (A*2/b*Y+B) := by
  have hs := sum_drop_le u hn hν w hg hA hY hr
  have hp : (Ito.later n).Nonempty := card_pos.mp (by rw [Ito.later_card]; exact hn)
  by_contra! hf
  have hu := sum_lt_sum_of_nonempty hp hf
  rw [sum_const,Ito.later_card,nsmul_eq_mul] at hu
  exact hu.not_ge hs

theorem exists_drop (u : E → ℝ) [IsProbabilityMeasure ν] (hn : 0 < n)
    (hν : ν ≪ G.law (2*n) (Ito.size b n)) (w : Difference.Window b (2*C) R)
    (hg : ∀ᵐ ω ∂ν, Label.Good C R ω) (hA : 0 ≤ A)
    (hY : ∀ θ, Ito.size b n * (∫ ω, Balance.total G u b ω ∂ν.map (Rotation.world G θ)) ≤ Y)
    (hr : ∀ θ, ∀ j ∈ Ito.later n,
      (∫ x, ∑ i, Rotation.rate G u (Ito.time b n j.val) x i ∂scene G θ ν j) ≤
        A * (∫ x, ∑ i, Difference.cost G u b (Ito.time b n j.val) x i ∂scene G θ ν j) + B) :
    ∃ j ∈ Ito.later n, drop G u b ν j ≤ π/2 * (A*2/b*Y+B) :=
  exists_drop_on u hn hν w hg hA (fun θ _ => hY θ) (fun θ _ => hr θ)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Orbit
end
