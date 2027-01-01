module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Measure
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integrate the projected bound uniformly over the disk. The constant
contains the aperture and the area, independent of the source legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward

open Critical MeasureTheory Filter Real Set Metric
open NonGaussian (betaChi)
open Selection.Letter.Packet.Field.Plane (zeroMirror)
open scoped Topology ENNReal RealInnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {Δ : ℝ} (T : Component Q Δ)
    (hr : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)

namespace Component

variable (z : ℂ) (R : ℝ) (r : Spacing)

def form (x y : Fourth Q) := ⟪pull Q (T.row z R r),mixed hr x y⟫

def price (T : Component Q Δ) (z : ℂ) (R : ℝ) (r : Spacing) :=
  (∫ y in ball z R, |weight z R y|) * T.cost r

theorem form_value (x y : Fourth Q) :
    T.form hr z R r x y = ∫ w in ball z R, weight z R w *
      ⟪pull Q (T.insertion r w),mixed hr x y⟫ := by
  let A := (pull Q).toContinuousLinearMap
  have hv := T.row_integrable z R r
  change ⟪A (∫ w in ball z R, weight z R w • T.insertion r w),mixed hr x y⟫ = _
  rw [← A.integral_comp_comm hv,real_inner_comm,← integral_inner (A.integrable_comp hv)]
  refine integral_congr_ae (.of_forall fun w => ?_)
  dsimp only
  rw [map_smul,real_inner_smul_right,real_inner_comm]
  rfl

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hQ : Q ∈ clusterLaws ν S p) (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hc : Stress.ConformalLaw Q Δ)

include hν hS hQ hn hc

theorem slot_bound {x y : Fourth Q} (hx : x ∈ supported Q r.val)
    (hy : y ∈ supported Q r.val) (w : ℂ) :
    |⟪pull Q (T.insertion r w),mixed hr x y⟫| ≤
      T.cost r * sqrt (‖wave Q x‖ * ‖x‖) * ‖y‖ := by
  obtain ⟨Z,hz,he,hm⟩ := T.slot r w
  rw [hz,← he,inner_neg_left,abs_neg]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,mul_pow,Real.sq_sqrt (by positivity),← mul_assoc]
  exact mixed_bound hν hS hQ hn hc r.property hr hm hx hy

theorem form_bound {x y : Fourth Q} (hx : x ∈ supported Q r.val)
    (hy : y ∈ supported Q r.val) :
    T.form hr z R r x y ^ 2 ≤ T.price z R r ^ 2 * ‖wave Q x‖ * ‖x‖ * ‖y‖^2 := by
  let A := sqrt (‖wave Q x‖ * ‖x‖) * ‖y‖
  have h₁ : IntegrableOn (weight z R) (ball z R) :=
    ((weight_continuous z R).continuousOn.integrableOn_compact
      (isCompact_closedBall z R)).mono_set ball_subset_closedBall
  have h₂ : |T.form hr z R r x y| ≤ T.price z R r * A := by
    rw [form_value,price,mul_assoc,← integral_mul_const]
    refine (abs_integral_le_integral_abs).trans ?_
    apply integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (h₁.abs.mul_const _) ?_
    refine .of_forall fun w => ?_
    dsimp only
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    simpa only [A,mul_assoc] using T.slot_bound hr r hν hS hQ hn hc hx hy w
  have he := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  rw [sq_abs,mul_pow,show A^2 = (‖wave Q x‖ * ‖x‖) * ‖y‖^2 from by
    unfold A; rw [mul_pow,sq_sqrt (by positivity)]] at he
  exact he.trans_eq (by ring)

end Component

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward
end
