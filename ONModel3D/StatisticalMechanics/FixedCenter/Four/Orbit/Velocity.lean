module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Orbit.Endpoint
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Swing.Result
import Mathlib.Tactic

/-! Integrate the velocity over the quarter-turn at a fixed node. The
observations in the velocity integral are taken under the rotated scene. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Orbit

open MeasureTheory Finset Real Four.Stream
open Leaf (Side)

variable {N : ℕ+} {V E : Type} {m n : ℕ} {b C R Y A B : ℝ}

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : Graph N V E} {ν : Measure (World N V E (2*n))} {j : Fin (2*n)}
variable (u : E → ℝ) (hn : 0 < n)
  (hν : ν ≪ G.law (2*n) (Ito.size b n))
  (w : Difference.Window b (2*C) R) (hg : ∀ᵐ ω ∂ν, Label.Good C R ω)

def velocity (G : Graph N V E) (u : E → ℝ) (b : ℝ) (ν : Measure (World N V E (2*n)))
    (j : Fin (2*n)) (θ : ℝ) :=
  ∫ x, ∑ i, Rotation.rate G u (Ito.time b n j.val) x i ∂scene G θ ν j

include w hn
theorem velocity_eq (G : Graph N V E) (ν : Measure (World N V E (2*n)))
    (hj : j ∈ Ito.later n) :
    velocity G u b ν j =
      fun θ => ∫ x, Swing.total G u (Ito.time b n j.val) θ x ∂scene G 0 ν j := by
  funext θ
  rw [velocity,Velocity.integral_map_eq G u (w.pos (Ito.time_mem w.hb hn hj).1),
    ← scene_turn G θ]

variable [IsProbabilityMeasure ν]
include hν hg

theorem integrable_velocity (hj : j ∈ Ito.later n) :
    IntervalIntegrable (velocity G u b ν j) volume 0 (π/2) := by
  have := scene_probability G 0 ν j
  rw [velocity_eq u hn w G ν hj]
  exact Swing.intervalIntegrable G u (w.pos (Ito.time_mem w.hb hn hj).1)
    (scene_ac hν w.hb hn 0 j) (good G w hn hg hj)

theorem integral_velocity (hj : j ∈ Ito.later n) :
    drop G u b ν j = ∫ θ in (0:ℝ)..π/2, velocity G u b ν j θ := by
  have := scene_probability G 0 ν j
  rw [drop_eq G w hn hg u hj,velocity_eq u hn w G ν hj]
  exact Swing.integral G u (w.pos (Ito.time_mem w.hb hn hj).1)
    (scene_ac hν w.hb hn 0 j) (good G w hn hg hj)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Orbit
end
