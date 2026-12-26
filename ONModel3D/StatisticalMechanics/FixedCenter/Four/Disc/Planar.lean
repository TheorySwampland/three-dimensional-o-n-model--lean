module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Disc.Jacobian
import Mathlib.Tactic.Positivity

/-! The radial bound and preservation of volume under a change
of sign imply a two-fold bound for each planar coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Disc

open MeasureTheory Real PhaseDiagram
open scoped ENNReal

variable {u d : ℝ}

def move (u d : ℝ) (neg : Bool) (z : ℂ) :=
  Push.signed neg ((stretch u d ‖z‖ : ℂ) * (Normal.parts z).2)

theorem measurable_move (u d : ℝ) (neg : Bool) : Measurable (move u d neg) :=
  (Push.measurable_signed neg).comp
    ((Complex.continuous_ofReal.measurable.comp
      ((continuous_stretch u d).measurable.comp measurable_norm)).mul
      (measurable_subtypeVal.comp Normal.measurable_parts.snd))

theorem move_zero (hu : 0 ≤ u) (z : ℂ) : move u 0 false z = (√u : ℂ) * z := by
  change (√(u*‖z‖^2+0) : ℂ) * (Normal.parts z).2 = _
  rw [add_zero, sqrt_mul hu, sqrt_sq (norm_nonneg _), Complex.ofReal_mul, mul_assoc]
  exact congrArg ((√u:ℂ) * ·) (Normal.polar_parts z)

theorem signed_preserving (neg : Bool) : MeasurePreserving (Push.signed neg) := by
  cases neg
  · exact MeasurePreserving.id _
  exact Measure.measurePreserving_neg _

theorem lintegral_move (hu : 1/2 ≤ u) (hd : 0 ≤ d) (neg : Bool)
    {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f (move u d neg z)) ≤ 2 * ∫⁻ z, f z := by
  let F (p : ℝ × Circle) := f (Push.signed neg (Normal.polar p))
  have hm : Measurable F :=
    hf.comp ((Push.measurable_signed neg).comp Normal.continuous_polar.measurable)
  have hg : Measurable (fun p : ℝ × Circle => F (stretch u d p.1,p.2)) :=
    hm.comp (((continuous_stretch u d).measurable.comp measurable_fst).prodMk measurable_snd)
  have hk : (∫⁻ p, F p ∂Normal.radial.prod XY.uniform) = ∫⁻ z, f z :=
    ((signed_preserving neg).comp Normal.polar_preserving).lintegral_comp hf
  rw [← hk, lintegral_prod _ hm.aemeasurable]
  refine le_trans (Normal.parts_preserving.lintegral_comp hg).le ?_
  rw [lintegral_prod _ hg.aemeasurable]
  exact lintegral_stretch hu hd hm.lintegral_prod_right'

theorem map_move (hu : 1/2 ≤ u) (hd : 0 ≤ d) (neg : Bool) :
    volume.map (move u d neg) ≤ (2 : ℝ≥0∞) • volume := by
  refine Measure.le_iff.mpr fun A hA => ?_
  rw [smul_apply, smul_eq_mul, ← lintegral_indicator_one hA,
    ← lintegral_indicator_one hA, lintegral_map (measurable_one.indicator hA) (measurable_move _ _ _)]
  exact lintegral_move hu hd neg (measurable_one.indicator hA)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Disc
end
