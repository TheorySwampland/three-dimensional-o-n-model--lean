module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Passage.Response
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify.Moment
import Mathlib.Tactic.Linarith

/-! Fix an interior interpolation time and obtain the endpoint densities
and the expected price at twice the amplified twist. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Experiment

open MeasureTheory Set Passage
open Heat (truncated regular_truncated)
open Transport (point energy)
open Coordinate (Gradient encode)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {u v : E → V} {J s₀ y : E → ℝ} {d : V → ℝ} {D t b h Y CL L K M s σ : ℝ} {R : ℕ}
  {π : Measure ((V → ℝ) × (V → ℝ))} {g : (V → ℝ) → V → ℝ}
local notation "X" => (V → ℝ)

open Split (plus minus base law density)

theorem interior_time (a : Setting u v J s₀ d D t b h Y π y CL L K M s R) :
    s ∈ Ioo (0 : ℝ) 1 :=
  ⟨a.pos.trans_le a.time.1, a.time.2.trans_lt (sub_lt_self 1 a.pos)⟩

theorem width_pos (a : Setting u v J s₀ d D t b h Y π y CL L K M s R) : 0 < b :=
  a.pos.trans_le a.lower

theorem time_product (a : Setting u v J s₀ d D t b h Y π y CL L K M s R) :
    t / 2 ≤ s * (1 - s) ∧ s * (1 - s) ≤ 1 := by
  have hs := interior_time a
  constructor
  · nlinarith only [mul_nonneg (sub_nonneg.mpr a.time.1) (sub_nonneg.mpr a.time.2),
      mul_le_mul_of_nonneg_left a.small a.pos.le]
  · nlinarith only [hs.2, sq_nonneg s]

theorem plus_density (a : Setting u v J s₀ d D t b h Y π y CL L K M s R) :
    Transport.HasDensity (Icc 0 d) (density d (plus u v J s₀ d)) (law d (plus u v J s₀ d)) :=
  (Split.plus_weight u v a.net.strength s₀ d).hasDensity a.box

theorem minus_density (a : Setting u v J s₀ d D t b h Y π y CL L K M s R) :
    Transport.HasDensity (Icc 0 d) (density d (minus u v J s₀ d)) (law d (minus u v J s₀ d)) :=
  (Split.minus_weight u v a.net.strength s₀ d).hasDensity a.box

theorem price_bound (a : Setting u v J s₀ d D t b h Y π y CL L K M s R) :
    price u v J y d L π s ≤ M + t * Fintype.card V +
      (D * t ^ 2 * Fintype.card V + s * (1 - s) * Y) := by
  obtain ⟨ha, hw, hi, he⟩ := a.entropy s (interior_time a)
  have := a.toReady.prob
  have := (Split.base_weight u v J d).prob a.box
  have hu := (Split.base_weight u v J d).integrable a.box
    (Amplify.continuous_price a.net (fun e => 2 * y e) d L).rexp.continuousOn
  exact Amplify.expected_price a.net a.box ((Change.Moment.log hu).mono a.second) ha hw hi he

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Experiment
end
