module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Power.Menu

/-! Normalize each terminal reading in its own positive unit before comparing powers. The constant reading pays only the endpoint mass. -/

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

variable {v N i n m p : ℕ} {τ : Length.Band}
local notation "ν" => XY.freeState τ
local notation "G" => Clock.graph τ N


namespace Mixed

theorem mass (h : Bounds) (hv : (2:ℝ)^v * Thermal.m τ ≤ 1) (hN : 2^v ≤ N) :
    Delay.whole τ v N (fun _ => 1) ≤ ENNReal.ofReal (cost h) := by
  rw [← one_mul (cost h)]
  refine average τ h hv hN zero_le_one measurable_const fun a b => ?_
  have ht := Length.Return.Active.band τ
  rw [lintegral_const,one_mul,Marked.law_mass _ _ _ zero_le_one,one_mul]
  exact ENNReal.ofReal_le_ofReal ((Length.Arrival.response_le
    (Length.in_band τ.property).1.le le_rfl a b).trans (le_add_of_nonneg_left (ht.axial_nonneg _)))

def scaled (a : ℝ) (X : Reading ↥(box N)) (r : ↥(box N) → ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal a)⁻¹ * X r

variable {a U : ℝ} {X : Reading ↥(box N)}

theorem scaled_test (a : ℝ) (hX : Measurable X) (m : ℕ) :
    Measurable fun r => scaled a X r ^ m :=
  (measurable_const.mul hX).pow_const m

theorem scaled_eq (ha : 0 < a) (X : Reading ↥(box N)) (r) :
    ENNReal.ofReal a * scaled a X r = X r := by
  rw [scaled,← mul_assoc,ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr ha).ne'
    ENNReal.ofReal_ne_top,one_mul]

theorem scaled_cost (ha : 0 < a) (hX : Measurable X)
    (h : Delay.whole τ v N (fun r => X r ^ m) ≤ ENNReal.ofReal (U * a^m)) :
    Delay.whole τ v N (fun r => scaled a X r ^ m) ≤ ENNReal.ofReal U := by
  have hp := ENNReal.ofReal_pos.mpr (pow_pos ha m)
  apply (ENNReal.mul_le_mul_iff_right hp.ne' ENNReal.ofReal_ne_top).mp
  rw [← ENNReal.ofReal_mul (pow_pos ha _).le,mul_comm (a^m)]
  refine le_trans (le_of_eq ?_) h
  rw [Delay.whole,Delay.whole,mul_left_comm,← final_scale _ (scaled_test a hX m)]
  have he (r) : ENNReal.ofReal (a^m) * scaled a X r ^ m = X r ^ m := by
    rw [ENNReal.ofReal_pow ha.le,← mul_pow,scaled_eq ha]
  simp only [he]

theorem pay {B : ℝ} (hb : 0 < B) (hX : Measurable X)
    {Y : Reading ↥(box N)} (h : ∀ r, r ≤ 1 → Y r ≤ ENNReal.ofReal B * X r)
    (he : Delay.whole τ v N X ≤ ENNReal.ofReal U) :
    Delay.whole τ v N Y ≤ ENNReal.ofReal (U*B) := by
  rw [mul_comm U,ENNReal.ofReal_mul hb.le]
  refine le_trans (b := ENNReal.ofReal B * Delay.whole τ v N X) ?_
    (mul_le_mul_right he _)
  rw [Delay.whole,Delay.whole,mul_left_comm (ENNReal.ofReal B),← final_scale _ hX]
  exact mul_le_mul_right (final_mono _ zero_le_one (fun r _ hr => h r hr)) _

theorem combine (hX : Measurable X) (hU : 0 ≤ U)
    (he : Delay.whole τ v N X ≤ ENNReal.ofReal U)
    {Y : Reading ↥(box N)} {V : ℝ} (hV : 0 ≤ V)
    (hh : Delay.whole τ v N Y ≤ ENNReal.ofReal V) :
    Delay.whole τ v N (fun r => X r + Y r) ≤ ENNReal.ofReal (U+V) := by
  rw [ENNReal.ofReal_add hU hV]
  refine (le_of_eq ?_).trans (add_le_add he hh)
  rw [Delay.whole,Delay.whole,Delay.whole,final_add _ hX,mul_add]

end Mixed

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Power
end
