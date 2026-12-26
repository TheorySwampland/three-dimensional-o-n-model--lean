module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Orbit.Velocity
import Mathlib.Tactic

/-! Sum the velocities first. This uses the cumulative time bound at a
single angle and does not choose an angle-dependent node. -/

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
variable [IsProbabilityMeasure ν]
include hn w hg

theorem sum_velocity_le (hA : 0 ≤ A) (θ : ℝ)
    (hY : Ito.size b n * (∫ ω, Balance.total G u b ω ∂ν.map (Rotation.world G θ)) ≤ Y)
    (hr : ∀ j ∈ Ito.later n,
      (∫ x, ∑ i, Rotation.rate G u (Ito.time b n j.val) x i ∂scene G θ ν j) ≤
        A * (∫ x, ∑ i, Difference.cost G u b (Ito.time b n j.val) x i ∂scene G θ ν j) + B) :
    (∑ j ∈ Ito.later n, velocity G u b ν j θ) ≤ n * (A*2/b*Y + B) := by
  have := rotate_probability G θ ν
  have hv := Excess.support G θ w.hR hg
  have hu : (∫ ω, Balance.total G u b ω ∂ν.map (Rotation.world G θ)) ≤
      n * (2/b * Y) := by
    refine le_of_mul_le_mul_left (hY.trans_eq ?_) (Ito.size_pos w.hb hn)
    have hb := w.hb
    calc
      Y = b/2 * (2/b * Y) := by field_simp
      _ = Ito.size b n * (n * (2/b * Y)) := by rw [← Ito.time_first b hn,Ito.time]; ring
  have hp (j) (hj : j ∈ Ito.later n) :
      velocity G u b ν j θ ≤ A * (∫ ω, Balance.charge G u b j.val ω
        ∂ν.map (Rotation.world G θ)) + B := by
    rw [← cost_eq G w hn hg u θ hj]
    exact hr j hj
  refine (sum_le_sum hp).trans ?_
  rw [sum_add_distrib,← mul_sum,← Balance.integral_total w G u hv hn,sum_const,
    Ito.later_card,nsmul_eq_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left hu hA) le_rfl).trans_eq (by ring)

include hν

theorem integrable_sum :
    IntervalIntegrable (fun θ => ∑ j ∈ Ito.later n, velocity G u b ν j θ)
      volume 0 (π/2) := by
  rw [show (fun θ => ∑ j ∈ Ito.later n, velocity G u b ν j θ) =
    ∑ j ∈ Ito.later n, velocity G u b ν j from funext fun θ => (Finset.sum_apply θ (Ito.later n) (velocity G u b ν)).symm]
  exact IntervalIntegrable.sum (Ito.later n)
    (fun _ hj => integrable_velocity u hn hν w hg hj)

theorem sum_drop_eq :
    (∑ j ∈ Ito.later n, drop G u b ν j) =
      ∫ θ in (0:ℝ)..π/2, ∑ j ∈ Ito.later n, velocity G u b ν j θ := by
  rw [intervalIntegral.integral_finsetSum (fun _ hj => integrable_velocity u hn hν w hg hj)]
  exact sum_congr rfl fun _ hj => integral_velocity u hn hν w hg hj

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Orbit
end
