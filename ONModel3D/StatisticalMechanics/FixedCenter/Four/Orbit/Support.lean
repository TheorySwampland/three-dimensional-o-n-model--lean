module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Orbit.Scene
import Mathlib.Tactic

/-! Each rotated scene remains in the compact radius box. At angle zero the
whole quarter-turn is admissible for the differentiation identity. -/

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

include w hg

theorem scene_support (θ : ℝ) (j : Fin (2*n)) :
    (∀ᵐ x ∂scene G θ ν j, Flow.Bounded (2*C) x.1) ∧
      ∀ᵐ x ∂scene G θ ν j, ∀ i, |x.2 i| ≤ R :=
  (Excess.support G θ w.hR hg).pushed j.isLt.le

theorem scene_region (θ : ℝ) (j : Fin (2*n)) :
    ∀ᵐ x ∂scene G θ ν j, x ∈ Balance.region N V E (2*C) R :=
  (scene_support G w hg θ j).1.and (scene_support G w hg θ j).2

include hn

theorem good (hj : j ∈ Ito.later n) :
    ∀ᵐ x ∂scene G 0 ν j, Swing.Good G (Ito.time b n j.val) (2*C) x := by
  rw [scene_zero]
  have hu : Balance.Support C R ν := ⟨hg.mono fun _ h => h.1,hg.mono fun _ h => h.2⟩
  obtain ⟨hc,hx⟩ := hu.pushed j.isLt.le
  filter_upwards [hc,hx] with x hq hp
  exact Swing.good_of_small G w.hb w.hK8 (Ito.time_mem w.hb hn hj).1
    (fun θ _ => Excess.bounded_turn G θ hq) (fun i => (hp i).trans w.hR8)

variable [IsProbabilityMeasure ν] [DecidableEq V] [DecidableEq E] (u : E → ℝ)

theorem integrable_gain (θ : ℝ) (hj : j ∈ Ito.later n) :
    Integrable (G.gain u (Ito.time b n j.val)) (scene G θ ν j) := by
  have := scene_probability G θ ν j
  rw [← Measure.restrict_eq_self_of_ae_mem (scene_region G w hg θ j)]
  exact (Balance.continuous_gain w G u (Ito.time_mem w.hb hn hj).1).integrableOn_compact
    (Balance.compact_region w N V E)

theorem integrable_cost (θ : ℝ) (hj : j ∈ Ito.later n) :
    Integrable (fun x => ∑ i, Difference.cost G u b (Ito.time b n j.val) x i)
      (scene G θ ν j) := by
  have := scene_probability G θ ν j
  rw [← Measure.restrict_eq_self_of_ae_mem (scene_region G w hg θ j)]
  exact (Balance.continuous_cost w G u (Ito.time_mem w.hb hn hj).1).integrableOn_compact
    (Balance.compact_region w N V E)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Orbit
end
