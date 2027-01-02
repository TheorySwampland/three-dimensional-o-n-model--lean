module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.One
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Transfer
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Real weights in the actual graph norm. Integrability is with respect
to Lebesgue measure, including the conformal conversion at the source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard

open Network Network.Flow MeasureTheory Filter
open Atlas (Cell embed embed_norm)
open QFTInfra.Foundation (Point)
open Spherical.Projection.Registration (Model)
open Mixed (Graph)
open Critical (Spacing)
open Letter.Period.Magnetic (N)
open Real (exp)
open scoped Classical ENNReal

variable {κ : Type} {F : Frame κ} (M : Model F)
    {r δ ε : ℝ} {f : SpinTest 2}

variable {M} {z : Atlas.Space} (d : Disk r z) (h : Admissible M r δ)

theorem test_small (f : SpinTest 2) : Small (test 1 f) f := by
  intro x
  simpa only [one_mul] using test_bound (f := f) zero_lt_one x

def legRate (M : Model F) (r δ : ℝ) := unit_price M * (factor M * (r⁻¹)^δ)

theorem legRate_pos (M : Model F) (hr : 0 < r) (δ : ℝ) : 0 < legRate M r δ :=
  mul_pos (unit_price_pos M)
    (mul_pos (factor_pos M) (Real.rpow_pos_of_pos (inv_pos.mpr hr) _))

namespace Disk

def amount (M : Model F) (δ : ℝ) (f : SpinTest 2) (i : Fin 2) (x : Point 2) :=
  d.w x * source δ (tick M r) f i x

def weightAt (M : Model F) (δ : ℝ) (f : SpinTest 2) (i : Fin 2) (x : Point 2) :=
  d.amount M δ f i x * M.price r (one M r i x)

theorem measurable_weight (M : Model F) (δ : ℝ) (f : SpinTest 2) (i : Fin 2) :
    Measurable (d.weightAt M δ f i) := by
  have hv : Measurable (conversion δ (tick M r)) :=
    ((Atlas.unit_smooth.continuous.measurable.comp (measurable_id.sub measurable_const)).div_const
      _).pow_const _
  have hx : Measurable (fun x => f x i) :=
    (Critical.projectTest (N := 2) i f).continuous.measurable
  exact (d.measurable.mul (hv.mul hx)).mul
    ((M.measurable_price r).comp (measurable_one M r i))

include h in
theorem bound (hf : Small ε f) (i : Fin 2) (x : Point 2) :
    |d.weightAt M δ f i x| ≤ legRate M r δ * ε * (d.w x * density x) := by
  rw [weightAt,amount,source,abs_mul,abs_mul,abs_mul,abs_of_nonneg (d.nonneg x),
    abs_of_pos (conversion_pos ..),abs_of_pos (M.price_pos ..)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul (h.scale x) (hf.component x i) (abs_nonneg _) (mul_nonneg (factor_pos M).le
      (Real.rpow_nonneg (inv_nonneg.mpr h.pos.le) _))) (d.nonneg x)) (M.price_pos ..).le).trans ?_
  have he := (abs_nonneg _).trans (hf.component x i)
  refine (mul_le_mul_of_nonneg_left (h.price i x)
    (mul_nonneg (d.nonneg x) (mul_nonneg (mul_nonneg (factor_pos M).le
      (Real.rpow_nonneg (inv_nonneg.mpr h.pos.le) _)) he))).trans_eq ?_
  unfold legRate
  ring

include h in
theorem finite (f : SpinTest 2) (i : Fin 2) : Integrable (d.weightAt M δ f i) := by
  refine (d.integrable.const_mul (legRate M r δ * test 1 f)).mono'
    (d.measurable_weight M δ f i).aestronglyMeasurable (.of_forall fun x => ?_)
  exact d.bound h (test_small f) i x

end Disk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard
end
