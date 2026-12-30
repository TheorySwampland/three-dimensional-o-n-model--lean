module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Relay.Collar.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Tail
import Mathlib.Tactic.Ring

/-! The moment of the prediction error bounds the probability
of rejecting a trial after averaging over the parent update. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Relay.Collar

open MeasureTheory StatisticalMechanics LayerBridge.Surface
open Equator.Window.Ramp.Budget.Plan.Scale
open Equator.Window.Ramp.Budget.Trial.Relay (cost limit budget budget_tail error)

variable {β α C N h x K : ℝ} {ν η : State} {r p : ℕ}
    {T D F : Finset Site} {g : SpinConfiguration 2 → Fin 2 → ℝ}

private theorem limit_pos (t : Plan.Scale.Level β ν α C N h r x) :
    0 < limit ν α N h r x :=
  mul_pos (keep_pos t.pos ..) (Real.rpow_pos_of_pos t.pos _)

private theorem cost_limit (t : Plan.Scale.Level β ν α C N h r x) :
    cost ν (trialRadius r N α h x) (wallRadius r N α h x) / limit ν α N h r x ≤
      N ^ (-(epsilon α * h) / 4) := by
  rw [div_le_iff₀ (limit_pos t),limit]
  refine t.full_bound.trans_eq ?_
  rw [mul_left_comm,← Real.rpow_add t.pos]
  congr 2
  ring

theorem exceptional (t : Plan.Scale.Level β ν α C N h r x) (hη : Updates β T η)
    (hg : ∀ i, Continuous fun τ => g τ i) (hp : Even p) (hK : 0 ≤ K)
    (he : (∫ τ, error β ν D F g τ ^ p ∂η.toMeasure) ≤
      (K * cost ν (trialRadius r N α h x) (wallRadius r N α h x)) ^ p) :
    η.toMeasure.real {σ | limit ν α N h r x < budget β ν T D F g σ} ≤
      K ^ p * N ^ (-(epsilon α * h) / 4 * p) := by
  have hc (l d : ℕ) : 0 ≤ cost ν l d :=
    mul_nonneg (sq_nonneg _) (div_nonneg (t.growth.free.axial_pos l).le
      (t.growth.free.axial_pos d).le)
  refine (budget_tail hη ν D F hg hp (limit_pos t)).trans ?_
  refine (div_le_div_of_nonneg_right he (pow_pos (limit_pos t) p).le).trans ?_
  rw [← div_pow, mul_div_assoc, Real.rpow_mul_natCast t.pos.le, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg hK (div_nonneg (hc _ _) (limit_pos t).le))
    (mul_le_mul_of_nonneg_left (cost_limit t) hK) p

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Relay.Collar
