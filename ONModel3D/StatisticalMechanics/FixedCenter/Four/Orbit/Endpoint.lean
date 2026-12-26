module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Orbit.Support
import Mathlib.Tactic

/-! Write the gain drop at one time as the average pointwise difference
under a common unrotated scene. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Orbit

open MeasureTheory Finset Real Four.Stream
open Leaf (Side)

variable {N : ℕ+} {V E : Type} {m n : ℕ} {b C R Y A B : ℝ}

variable [Fintype V] [Fintype E] {ν : Measure (World N V E (2*n))}
  {j : Fin (2*n)} (G : Graph N V E)
  (w : Difference.Window b (2*C) R) (hn : 0 < n)
  (hg : ∀ᵐ ω ∂ν, Label.Good C R ω)
variable [IsProbabilityMeasure ν] [DecidableEq V] [DecidableEq E] (u : E → ℝ)
include w hn hg

omit w hn hg [IsProbabilityMeasure ν] [DecidableEq V] [DecidableEq E] in
theorem scene_turn (θ : ℝ) (ν : Measure (World N V E m)) (j : Fin m) :
    scene G θ ν j = (scene G 0 ν j).map (Rotation.snapshot G θ) := by
  rw [scene_zero,scene_eq]

theorem gain_eq (θ : ℝ) (hj : j ∈ Ito.later n) :
    (∫ ω, G.gain u (Ito.time b n j.val) (now ω j.val) ∂ν.map (Rotation.world G θ)) =
      ∫ x, G.gain u (Ito.time b n j.val) x ∂scene G θ ν j :=
  (integral_map (Convert.continuous_now (2*n) j.val).measurable.aemeasurable
    (integrable_gain G w hn hg u θ hj).aestronglyMeasurable).symm

theorem cost_eq (θ : ℝ) (hj : j ∈ Ito.later n) :
    (∫ x, ∑ i, Difference.cost G u b (Ito.time b n j.val) x i ∂scene G θ ν j) =
      ∫ ω, Balance.charge G u b j.val ω ∂ν.map (Rotation.world G θ) :=
  integral_map (Convert.continuous_now (2*n) j.val).measurable.aemeasurable
    (integrable_cost G w hn hg u θ hj).aestronglyMeasurable

theorem start_eq (hj : j ∈ Ito.later n) :
    (∫ ω, G.gain u (Ito.time b n j.val) (now ω j.val) ∂ν) =
      ∫ x, G.gain u (Ito.time b n j.val) x ∂scene G 0 ν j := by
  have h := gain_eq G w hn hg u 0 hj
  rwa [show Rotation.world (m := 2*n) G 0 = id from funext (Rotation.world_zero G),
    Measure.map_id] at h

theorem drop_eq (hj : j ∈ Ito.later n) :
    drop G u b ν j =
      ∫ x, G.gain u (Ito.time b n j.val) x -
        G.gain u (Ito.time b n j.val) (Rotation.snapshot G (π/2) x) ∂scene G 0 ν j := by
  have h₀ := integrable_gain G w hn hg u 0 hj
  have h₁ := integrable_gain G w hn hg u (π/2) hj
  have hm := Velocity.measurable_snapshot G (π/2)
  rw [scene_turn G (π/2)] at h₁
  rw [drop,start_eq G w hn hg u hj,gain_eq G w hn hg u (π/2) hj,scene_turn G (π/2),
    integral_map hm.aemeasurable h₁.aestronglyMeasurable]
  exact (integral_sub h₀ (h₁.comp_measurable hm)).symm

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Orbit
end
