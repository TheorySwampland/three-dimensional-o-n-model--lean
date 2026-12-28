module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Normalize.Radial.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Normalize.Mean

/-! The majorant of the radial divided differences is continuous
and has a small integral. Neither bound depends on the cardinality
of the auxiliary tuple. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Normalize.Radial

open MeasureTheory
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale (State)
local notation "Ω" => SpinConfiguration 2

variable {I J : Type} [Fintype I] [Fintype J]
  {π : State} {X Y : Ω → Slot I J → ℝ} {M V E : ℝ}

theorem continuous_price (hx : Continuous X) (hy : Continuous Y) (K t lo : ℝ) :
    Continuous (fun σ => price K t lo (X σ) (Y σ)) := by
  have hp := continuous_power hx
  have hq := ((continuous_energy hx).sub (continuous_const (y := (1:ℝ)))).pow 2
  have hu := (hy.sub hx).norm.pow 2
  exact continuous_const.mul ((continuous_const.mul
      ((continuous_const.mul hp).add (continuous_const.mul hu))).add
    (continuous_const.mul (continuous_const.mul (hq.add hu))))

private theorem average {p q u : Ω → ℝ}
    (hp : Integrable p π.toMeasure) (hq : Integrable q π.toMeasure)
    (hu : Integrable u π.toMeasure) (K t lo : ℝ) :
    (∫ σ, K^2 * rate t lo (p σ) (q σ) (u σ) ∂π.toMeasure) =
      K^2 * rate t lo (∫ σ, p σ ∂π.toMeasure) (∫ σ, q σ ∂π.toMeasure)
        (∫ σ, u σ ∂π.toMeasure) := by
  have h : Integrable (fun σ => 2*p σ + 2*u σ) π.toMeasure :=
    (hp.const_mul _).add (hu.const_mul _)
  have h' : Integrable (fun σ => 16 * (q σ + u σ)) π.toMeasure :=
    (hq.add hu).const_mul _
  unfold rate
  rw [integral_const_mul,integral_add (h.const_mul _) (h'.const_mul _),
    integral_const_mul,integral_const_mul,integral_add (hp.const_mul _) (hu.const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul,integral_add hq hu]

theorem mean (hx : Continuous X) (hy : Continuous Y)
    (hp : (∫ σ, power (X σ) ∂π.toMeasure) ≤ M)
    (hq : (∫ σ, (energy (X σ)-1)^2 ∂π.toMeasure) ≤ V)
    (hu : (∫ σ, ‖Y σ-X σ‖^2 ∂π.toMeasure) ≤ E) (K t lo : ℝ) :
    (∫ σ, price K t lo (X σ) (Y σ) ∂π.toMeasure) ≤ K^2 * rate t lo M V E := by
  have hi {f : Ω → ℝ} (hf : Continuous f) : Integrable f π.toMeasure :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have he := average (hi (continuous_power hx))
    (hi (((continuous_energy hx).sub (continuous_const (y := (1:ℝ)))).pow 2))
    (hi ((hy.sub hx).norm.pow 2)) K t lo
  refine he.trans_le (mul_le_mul_of_nonneg_left ?_ (sq_nonneg K))
  exact add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hp zero_le_two) (mul_le_mul_of_nonneg_left hu zero_le_two))
      (sq_nonneg _))
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (add_le_add hq hu) (by norm_num : (0:ℝ) ≤ 16)) (sq_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Normalize.Radial
