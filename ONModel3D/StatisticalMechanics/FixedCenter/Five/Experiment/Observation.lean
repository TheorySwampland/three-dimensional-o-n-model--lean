module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Experiment.Bound
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica.Result
import Mathlib.Tactic

/-! Apply the two concrete replica matrices. The initial reading uses a
single group. The dyadic difference uses two equally sized groups and
annihilates a common velocity. -/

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

open Linear (amplitude)

/-- One coefficient for the initial reading and every dyadic difference. -/
def coefficient (D CL : ℝ) : ℝ :=
  4 * (Change.factor D Tangent.charge CL / amplitude (8 * Coordinate.bound))

theorem coefficient_pos (hD : 0 ≤ D) (hCL : 0 ≤ CL) : 0 < coefficient D CL :=
  mul_pos (by norm_num) (div_pos (Change.factor_pos hD Tangent.charge_nonneg hCL)
    (Linear.amplitude_pos field_constant))

theorem initial (a : Setting u v J s₀ d D t b h Y π y CL L K M s R)
    (hg : Gradient π (truncated h) s (2 * h) g) (hCL : 0 ≤ CL) :
    Real.sqrt (R : ℝ) * reading a g 1 - work u v J y d b h π s ≤
      coefficient D CL * (M + R * (1 + K) ^ 2 * (Y + energy (truncated h) π s + Y)) := by
  have := a.toReady.prob
  have : Nonempty (Fin R) := ⟨⟨0, a.posR⟩⟩
  have hA := Linear.initial_dissipative_at (R := Fin R) field_constant s
  have hκ : Fintype.card (Option (Fin R)) ≤ 2 * R + 1 := by
    rw [Fintype.card_option, Fintype.card_fin]
    omega
  have hx := Tangent.move_initial_le a.toReady (interior_time a) hg hA dissipative_constant
  rw [Fintype.card_fin] at hx
  have hc := Tangent.charge_nonneg
  have hY := a.toReady.nonneg
  have hS := mixed a hg hCL (Replica.initial (Fin R)) one_pos hY hκ hA
    (hx.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hY) (by positivity)))
  have hb := width_pos a
  have hm := (hg.field_lipschitz hb a.box.pos
    (regular_truncated a.cut).nonneg_bound).choose_spec.continuous.measurable
  have ha := Linear.amplitude_pos field_constant
  have hu := Replica.initial_le (Fin R) ha (integrable_slope a hg) hm
    (hg.field_bounded hb a.box.pos) s b d (slope_nonneg a g) (velocity_nonneg a hg) hS
  rw [Fintype.card_fin] at hu
  rw [work_eq a hg]
  refine hu.trans ?_
  have hp := Change.factor_pos a.net.nonneg hc hCL
  have he := Transport.energy_nonneg (truncated h) π s
  have hM := a.gain
  rw [coefficient, mul_assoc 4, div_mul_eq_mul_div]
  exact le_mul_of_one_le_left (by positivity) (by norm_num)

theorem increment (a : Setting u v J s₀ d D t b h Y π y CL L K M s R)
    (hg : Gradient π (truncated h) s (2 * h) g) (hCL : 0 ≤ CL) (hσ : 0 < σ) :
    Real.sqrt (R : ℝ) * (reading a g σ - reading a g (2 * σ)) -
        4 * (work u v J y d b h π s + reading a g σ + reading a g (2 * σ)) ≤
      coefficient D CL * (M + R * (1 + K) ^ 2 *
        (Y + energy (truncated h) π s +
          (loss π d b h s σ + loss π d b h s (2 * σ)) / σ ^ 2)) := by
  have := a.toReady.prob
  have : Nonempty (Fin R) := ⟨⟨0, a.posR⟩⟩
  have hA := Linear.increment_dissipative_at (R := Fin R) field_constant s
  have hκ : Fintype.card (Option (Fin R ⊕ Fin R)) ≤ 2 * R + 1 := by
    rw [Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
    omega
  have hx := Tangent.move_increment_le a.toReady (interior_time a) hg hσ hA
    dissipative_constant (Linear.increment_const _ _)
  rw [Fintype.card_fin] at hx
  have he : 0 ≤ (loss π d b h s σ + loss π d b h s (2 * σ)) / σ ^ 2 :=
    div_nonneg (add_nonneg (Heat.predictionLoss_nonneg _ _ _ _)
      (Heat.predictionLoss_nonneg _ _ _ _)) (sq_nonneg _)
  have hS := mixed a hg hCL (Replica.increment (Fin R)) hσ he hκ hA hx
  have hb := width_pos a
  have hm := (hg.field_lipschitz hb a.box.pos
    (regular_truncated a.cut).nonneg_bound).choose_spec.continuous.measurable
  have ha := Linear.amplitude_pos field_constant
  have hu := Replica.increment_le (Fin R) ha hσ (integrable_slope a hg) hm
    (hg.field_bounded hb a.box.pos) s b d (slope_nonneg a g) (velocity_nonneg a hg)
    (mul_nonneg (Change.factor_pos a.net.nonneg Tangent.charge_nonneg hCL).le
      (add_nonneg a.gain (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
        (add_nonneg (add_nonneg a.toReady.nonneg (Transport.energy_nonneg _ _ _)) he)))) hS
  rw [Fintype.card_fin] at hu
  rw [work_eq a hg, coefficient, mul_assoc 4 (Change.factor _ _ _ / _), div_mul_eq_mul_div]
  exact hu

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Experiment
end
