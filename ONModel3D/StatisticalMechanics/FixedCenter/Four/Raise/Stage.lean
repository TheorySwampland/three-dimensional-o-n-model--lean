module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Raise.Disc
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle.Circle
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic

/-! Increase one planar radius by contracting the transverse
coordinates. We retain the original phase, including the choice of
phase zero when the original projection vanishes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Raise

open MeasureTheory PhaseDiagram LeeYang
open QuantumFieldTheory.SpinField.Critical.Charge
open Moderate.Coupling (Distinct)
open scoped ENNReal

variable {N : ℕ+} {a b c d : Fin N}

open Large.Angle (phase)
variable {u : ℝ}

theorem measurable_phase (a b : Fin N) : Measurable (phase a b) := by
  have hc : Continuous Circle.exp := by fun_prop
  exact hc.measurable.comp (Complex.measurable_arg.comp (continuous_coord a b).measurable)

/-- One planar increase. The factor `u` multiplies the squared transverse norm. -/
def stage (hab : a ≠ b) (hu : u ∈ Set.Ico (1 / 2 : ℝ) 1) (s : Spin N) : Spin N :=
  joinSpin hab (contract hu (spinProj a b s), phase a b s)

theorem measurable_stage (hab : a ≠ b) (hu : u ∈ Set.Ico (1 / 2 : ℝ) 1) :
    Measurable (stage hab hu) :=
  (continuous_joinSpin hab).measurable.comp
    (((continuous_contract hu).comp (continuous_spinProj a b)).measurable.prodMk
      (measurable_phase a b))

theorem sq_stage (hab : a ≠ b) (hu : u ∈ Set.Ico (1 / 2 : ℝ) 1) (s : Spin N) :
    ‖coord a b (stage hab hu s)‖ ^ 2 = u * ‖coord a b s‖ ^ 2 + (1 - u) := by
  rw [stage, coord_joinSpin, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, discRadius_sq_contract, norm_coord_sq hab]
  ring

theorem arg_stage (hab : a ≠ b) (hu : u ∈ Set.Ico (1 / 2 : ℝ) 1) (s : Spin N) :
    Complex.arg (coord a b (stage hab hu s)) = Complex.arg (coord a b s) := by
  rw [stage, coord_joinSpin, Complex.arg_ofReal_mul (discRadius_contract hu _)]
  exact Circle.arg_exp (Complex.neg_pi_lt_arg _) (Complex.arg_le_pi _)

theorem stage_other (hab : a ≠ b) (hu : u ∈ Set.Ico (1 / 2 : ℝ) 1) (s : Spin N)
    {k : Fin N} (ha : k ≠ a) (hb : k ≠ b) :
    (stage hab hu s).val k = Real.sqrt u * s.val k := by
  rw [stage, joinSpin_other _ _ _ _ ha hb]
  rfl

theorem coord_stage_other (hab : a ≠ b) (hu : u ∈ Set.Ico (1 / 2 : ℝ) 1) (s : Spin N)
    (hca : c ≠ a) (hcb : c ≠ b) (hda : d ≠ a) (hdb : d ≠ b) :
    coord c d (stage hab hu s) = (Real.sqrt u : ℂ) * coord c d s := by
  rw [coord, coord, stage_other hab hu s hca hcb, stage_other hab hu s hda hdb]
  push_cast
  ring

theorem sq_stage_other (hab : a ≠ b) (hu : u ∈ Set.Ico (1 / 2 : ℝ) 1) (s : Spin N)
    (hca : c ≠ a) (hcb : c ≠ b) (hda : d ≠ a) (hdb : d ≠ b) :
    ‖coord c d (stage hab hu s)‖ ^ 2 = u * ‖coord c d s‖ ^ 2 := by
  rw [coord_stage_other hab hu s hca hcb hda hdb, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by linarith [hu.1] : 0 ≤ u)]

theorem stage_joinSpin (hab : a ≠ b) (hu : u ∈ Set.Ico (1 / 2 : ℝ) 1)
    {z : Disc a b} (hz : 0 < discRadius z) (θ : Circle) :
    stage hab hu (joinSpin hab (z, θ)) = joinSpin hab (contract hu z, θ) := by
  have hp : phase a b (joinSpin hab (z, θ)) = θ := by
    change Circle.exp (Complex.arg (coord a b (joinSpin hab (z, θ)))) = θ
    rw [coord_joinSpin, Complex.arg_ofReal_mul hz, Circle.exp_arg]
  rw [stage, spinProj_joinSpin, hp]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Raise
end
