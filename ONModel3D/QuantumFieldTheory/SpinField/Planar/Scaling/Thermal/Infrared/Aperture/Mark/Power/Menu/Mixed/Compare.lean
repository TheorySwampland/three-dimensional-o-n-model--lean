module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Power.Menu.Mixed.Normalize

/-! For any order up to the paid odd moment compare the normalized product to one plus the two high powers. A zero exponent still incurs the mass term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Power

open Filter MeasureTheory NonGaussian Bridge Bridge.Chain
open StatisticalMechanics.PhaseDiagram
open Scaling.Record
open Contact (clock window)
open Critical (slidingConstant slidingConstant_pos)
open scoped ENNReal Classical

open NonGaussian.Long.Cone.Order
open NonGaussian.Long.Cone.Calm (cellMax measurable_cellMax)
open Prediction (observedSites)
open Relative (block)

namespace Mixed

variable {τ : Length.Band} {v N p m : ℕ} {a b U V : ℝ} {X Y : Reading ↥(box N)}

private theorem product (x y : ℝ≥0∞) (hp : p+1 ≤ m) :
    x * y^p ≤ 1 + x^m + y^m := by
  rcases le_total x y with h | h
  · have hh : x * y^p ≤ y^(p+1) := by
      rw [pow_succ']
      exact mul_le_mul_left h _
    rcases le_total 1 y with hy | hy
    · exact hh.trans ((pow_le_pow_right' hy hp).trans le_add_self)
    exact hh.trans ((pow_le_one' hy _).trans
      ((le_self_add).trans le_self_add))
  have hh : x * y^p ≤ x^(p+1) := by
    rw [pow_succ']
    exact mul_le_mul_right (pow_le_pow_left' h _) _
  rw [add_assoc]
  rcases le_total 1 x with hx | hx
  · exact hh.trans ((pow_le_pow_right' hx hp).trans (le_self_add.trans le_add_self))
  exact hh.trans ((pow_le_one' hx _).trans le_self_add)

theorem pair (h : Bounds) (hv : (2:ℝ)^v * Thermal.m τ ≤ 1) (hN : 2^v ≤ N)
    (hp : p+1 ≤ m) (ha : 0 < a) (hb : 0 < b)
    (hX : Measurable X) (hY : Measurable Y) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hx : Delay.whole τ v N (fun r => X r ^ m) ≤ ENNReal.ofReal (U * a^m))
    (hy : Delay.whole τ v N (fun r => Y r ^ m) ≤ ENNReal.ofReal (V * b^m)) :
    Delay.whole τ v N (fun r => X r * Y r ^ p) ≤
      ENNReal.ofReal ((cost h + (U+V)) * (a*b^p)) := by
  have hm := (scaled_test a hX m).add (scaled_test b hY m)
  have hl := combine (measurable_const (a := (1:ℝ≥0∞))) (cost_pos h).le (mass h hv hN)
    (add_nonneg hU hV) (combine (scaled_test a hX m) hU (scaled_cost ha hX hx)
      hV (scaled_cost hb hY hy))
  refine pay (by positivity) (measurable_const.add hm) (fun r _ => ?_) hl
  rw [ENNReal.ofReal_mul ha.le,ENNReal.ofReal_pow hb.le]
  refine le_trans (le_of_eq ?_) (mul_le_mul_right
    ((product (scaled a X r) (scaled b Y r) hp).trans_eq (add_assoc _ _ _)) _)
  rw [mul_mul_mul_comm,← mul_pow,scaled_eq ha,scaled_eq hb]

theorem single (h : Bounds) (hv : (2:ℝ)^v * Thermal.m τ ≤ 1) (hN : 2^v ≤ N)
    (hp : p ≤ m) (hb : 0 < b) (hY : Measurable Y) (hV : 0 ≤ V)
    (hy : Delay.whole τ v N (fun r => Y r ^ m) ≤ ENNReal.ofReal (V * b^m)) :
    Delay.whole τ v N (fun r => Y r ^ p) ≤ ENNReal.ofReal ((cost h + V) * b^p) := by
  have hl := combine (measurable_const (a := (1:ℝ≥0∞))) (cost_pos h).le
    (mass h hv hN) hV (scaled_cost hb hY hy)
  refine pay (pow_pos hb _) (measurable_const.add (scaled_test b hY m)) (fun r _ => ?_) hl
  have hh : scaled b Y r ^ p ≤ 1 + scaled b Y r ^ m := by
    rcases le_total 1 (scaled b Y r) with hv | hv
    · exact (pow_le_pow_right' hv hp).trans le_add_self
    exact (pow_le_one' hv _).trans le_self_add
  refine le_trans (le_of_eq ?_) (mul_le_mul_right hh _)
  rw [ENNReal.ofReal_pow hb.le,← mul_pow,scaled_eq hb]

end Mixed

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Power
end
