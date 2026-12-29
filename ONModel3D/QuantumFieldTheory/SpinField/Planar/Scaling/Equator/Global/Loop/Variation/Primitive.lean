module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Primitive.Work
import UniqueCFT.Selection.Loop.Balance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The first variation of the radial mean at a fixed opening. The
single-shoulder contribution cancels against the disk perimeter term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation

open MeasureTheory Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Shoulder Shoulder.Fillet UniqueCFT.Selection.WingMotion
open UniqueCFT.Selection.Loop (disk_balance pair_continuous)

variable {S : Finset Sweep.Site → ℝ} {M D B C β a b : ℝ}
    (hs : StripEntropy S M) (he : ExteriorDecay S)
    (hd : 0 ≤ D) (hh : Step.HalfBound S D)
    (hi : UnitForce S B) (hg : Balance S B) (hf : ForceControl (force S) B C)
    (hb : β ∈ Ioc 0 B) (hB : B ≤ 1/2)

def rate (S : Finset Sweep.Site → ℝ) (β x y : ℝ) :=
  π/2 * freeSlope S β x + π * payment S (exp x) (exp y) β

private theorem half_angle (hb : β ∈ Ioc 0 (1/2:ℝ)) :
    sin β + tan (β/2) * (1-cos β) = 2*tan (β/2) := by
  rw [cos_half_ratio hb,sin_eq_two_mul_tan_half_div_one_add_tan_half_sq]
  field_simp
  ring

private theorem disk_gap_rate (S : Finset Sweep.Site → ℝ) (x : ℝ) :
    straightLog S x - pairLog S x =
      2 * (exp x ^ 2 * rootMean S (exp x) -
        exp x * (stripCeiling S / 2)) := by
  unfold straightLog pairLog contactRate stripGap
  ring

include hs hi hg hb hB in
theorem rate_eq (x y : ℝ) :
    rate S β x y =
      π/2 * (straightLog S x - pairLog S x) +
      π/β * (exp x * (stripCeiling S/2 * (β-sin β)) -
        radiusRate S (exp y) β (exp x) * exp x) := by
  have ha : β ∈ Ioc 0 (1/2:ℝ) := ⟨hb.1,hb.2.trans hB⟩
  obtain ⟨hm,ht,_⟩ := hi (exp x) (exp_pos _) β hb
  have hj := (hi.joint hs hg (exp_pos x) (exp_pos y) hb).1
  have hw : radiusRate S (exp y) β (exp x) * exp x =
      exp x * tan (β/2) * (stripCeiling S / 2 * (1-cos β)) -
        exp x^2 * (2*tan (β/2)-β) * rootMean S (exp x) +
        deficit S (exp x) β/2 - β*payment S (exp x) (exp y) β :=
    (mul_comm _ _).trans (radius_decomposition hs (exp_pos x) ha hm hj ht)
  have hd := eq_sub_of_add_eq (half_angle ha)
  rw [rate,freeSlope,tangentFactor,hw,disk_gap_rate,hd]
  have := hb.1
  field_simp
  ring

include hs he hd hh hi hg hf hb hB in
theorem primitive (y : ℝ) (hab : a ≤ b) :
    IntegrableOn (fun x => rate S β x y) (Ioc a b) ∧
    Radial.mean S β b y - Radial.mean S β a y = ∫ x in Ioc a b, rate S β x y := by
  let Q := stripCeiling S / 2 * (β - sin β)
  let P := fun x => straightLog S x - pairLog S x
  let V := fun x => radiusRate S (exp y) β (exp x) * exp x
  have hp₀ : IntegrableOn P (Ioc a b) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
      ((hs.integrable_straight a b).sub
        ((pair_continuous hs).intervalIntegrable _ _))
  have hexp : IntegrableOn exp (Ioc a b) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (continuous_exp.intervalIntegrable _ _)
  obtain ⟨hv,hh⟩ := log_increment hs he hd hh hi hg hf hb hB hab y
  have hz : IntegrableOn (fun x => exp x * Q - V x) (Ioc a b) := (hexp.mul_const Q).sub hv
  have hp : (fun x => rate S β x y) =
      fun x => π/2 * P x + π/β * (exp x * Q - V x) :=
    funext fun x => rate_eq hs hi hg hb hB x y
  rw [hp]
  refine ⟨(hp₀.const_mul _).add (hz.const_mul _),?_⟩
  have hu : π * (∫ x in Ioc a b, P x) = diskLog S b - diskLog S a := by
    rw [←intervalIntegral.integral_of_le hab]
    exact disk_balance hs _ _
  have he' : (∫ x in Ioc a b, exp x) = exp b - exp a := by
    rw [←intervalIntegral.integral_of_le hab,integral_exp]
  have hw : (∫ x in Ioc a b, V x) =
      angleWork S (exp b) (exp y) β - angleWork S (exp a) (exp y) β := hh.symm
  have hv' : IntegrableOn V (Ioc a b) := hv
  rw [integral_add (hp₀.const_mul _) (hz.const_mul _),integral_const_mul,integral_const_mul,
    integral_sub (hexp.mul_const Q) hv',integral_mul_const,he',hw,
    mean_formula hs hi hg hf hb hB,mean_formula hs hi hg hf hb hB]
  unfold Q at *
  linarith only [hu]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation
end
