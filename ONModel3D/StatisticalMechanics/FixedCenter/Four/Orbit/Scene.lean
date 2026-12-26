module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Orbit.Definition
import Mathlib.Tactic

/-! Observation and rotation commute. The snapshot law inherits probability
and absolute continuity from the full path law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Orbit

open MeasureTheory Finset Real Four.Stream
open Leaf (Side)

variable {N : ℕ+} {V E : Type} {m n : ℕ} {b C R Y A B : ℝ}

variable [Fintype V] [Fintype E] {G : Graph N V E} {ν : Measure (World N V E m)}

theorem scene_eq (G : Graph N V E) (θ : ℝ) (ν : Measure (World N V E m)) (j : Fin m) :
    scene G θ ν j =
      (ν.map (Balance.snapshot j.val)).map (Rotation.snapshot G θ) := by
  rw [scene,Measure.map_map (Convert.continuous_now _ _).measurable
    (Excess.continuous_world G θ _).measurable,
    Measure.map_map (Velocity.measurable_snapshot _ _) (Balance.continuous_snapshot _).measurable]
  rfl

theorem scene_zero (G : Graph N V E) (ν : Measure (World N V E m)) (j : Fin m) :
    scene G 0 ν j = ν.map (Balance.snapshot j.val) := by
  rw [scene_eq,show Rotation.snapshot G 0 = id from funext (Rotation.snapshot_zero G),
    Measure.map_id]

variable [IsProbabilityMeasure ν]

theorem rotate_probability (G : Graph N V E) (θ : ℝ) (ν : Measure (World N V E m))
    [IsProbabilityMeasure ν] : IsProbabilityMeasure (ν.map (Rotation.world G θ)) :=
  (Measure.isProbabilityMeasure_map_iff
    (Excess.continuous_world G θ m).measurable.aemeasurable).mpr inferInstance

theorem scene_probability (G : Graph N V E) (θ : ℝ) (ν : Measure (World N V E m))
    [IsProbabilityMeasure ν] (j : Fin m) : IsProbabilityMeasure (scene G θ ν j) := by
  have := rotate_probability G θ ν
  exact (Measure.isProbabilityMeasure_map_iff
    (Convert.continuous_now m j.val).measurable.aemeasurable).mpr inferInstance

omit [IsProbabilityMeasure ν] in
theorem scene_ac [DecidableEq E] {ν : Measure (World N V E (2*n))}
    (hν : ν ≪ G.law (2*n) (Ito.size b n)) (hb : 0 < b) (hn : 0 < n)
    (θ : ℝ) (j : Fin (2*n)) : scene G θ ν j ≪ G.snap (Ito.time b n j.val) := by
  have ht := Rotation.world_preserving G θ (2*n) (Ito.size b n)
  have hr := hν.map ht.measurable
  rw [ht.map_eq] at hr
  have hp := Balance.snapshot_preserving G hb hn j.isLt.le
  have hs := hr.map hp.measurable
  rw [hp.map_eq] at hs
  exact hs

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Orbit
end
