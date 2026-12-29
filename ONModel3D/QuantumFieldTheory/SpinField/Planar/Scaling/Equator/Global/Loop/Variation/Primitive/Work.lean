module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Radial.Sector
public import UniqueCFT.Entropy.Loop.Fillet.Equation
public import UniqueCFT.Entropy.Loop.Fillet.Cesaro
public import UniqueCFT.Selection.PotentialFillet
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The uniform opening average and its increment on the log-radius axis.
The half-disk estimate controls the remote edge of the moving platform. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation

open MeasureTheory Set Real
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Shoulder Shoulder.Fillet

variable {S : Finset Sweep.Site → ℝ} {M D B C β a b : ℝ}
    (hs : StripEntropy S M) (he : ExteriorDecay S)
    (hd : 0 ≤ D) (hh : Step.HalfBound S D)
    (hi : UnitForce S B) (hg : Balance S B) (hf : ForceControl (force S) B C)
    (hb : β ∈ Ioc 0 B) (hB : B ≤ 1/2)

include hs he hd hh hi hg hf hb hB in
theorem log_increment (hab : a ≤ b) (y : ℝ) :
    IntegrableOn (fun x => radiusRate S (exp y) β (exp x) * exp x) (Ioc a b) ∧
    angleWork S (exp b) (exp y) β - angleWork S (exp a) (exp y) β =
      ∫ x in Ioc a b, radiusRate S (exp y) β (exp x) * exp x := by
  have hp := (depth_range (exp_pos b) (exp_pos y) hb.1 (angle_small ⟨hb.1.le,hb.2.trans hB⟩)).1
  have hexp := exp_le_exp.mpr hab
  obtain ⟨hj, hw⟩ := angleWork_sub hs hi hg hf (exp_pos a) (exp_pos y) hb hB he hexp
    (fun _ hε => platform_cesaro hs.submod hs.site he hd hh
      (add_pos (exp_pos b) (exp_pos y)) hp hε)
  have hd := fun r (_ : r ∈ Ioo (min a b) (max a b)) => hasDerivAt_exp r
  have hn := fun r (_ : r ∈ Ioo (min a b) (max a b)) => (exp_pos r).le
  rw [←intervalIntegrable_iff_integrableOn_Ioc_of_le hexp] at hj
  rw [hw,←intervalIntegrable_iff_integrableOn_Ioc_of_le hab,
    ←intervalIntegral.integral_of_le hab,←intervalIntegral.integral_of_le hexp]
  exact ⟨(intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg
    continuous_exp.continuousOn hd hn).mpr hj,
    (intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (g := radiusRate S (exp y) β) continuous_exp.continuousOn hd hn).symm⟩

include hs hi hg hf hb hB in
theorem mean_formula (x y : ℝ) :
    Radial.mean S β x y = (diskLog S x + diskLog S y) / 2 +
      π / β * ((exp x+exp y) * (stripCeiling S/2 * (β-sin β)) -
        angleWork S (exp x) (exp y) β) := by
  have hj := angular_force_integrable hf (exp_pos x) (exp_pos y) hb
  have hw := angleWork_eq hs hi hg hf (exp_pos x) (exp_pos y) hb hB
  simp only [Radial.mean, Radial.endpoint, loopProfile]
  rw [integral_add (integrable_const _) (hj.const_mul _), integral_const_mul,
    setIntegral_const, Real.volume_real_Ioc, sub_zero, max_eq_left hb.1.le, smul_eq_mul, hw]
  have := hb.1
  field_simp
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation
end
