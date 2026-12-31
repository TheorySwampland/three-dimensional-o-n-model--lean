module

import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.UnitShell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Focus.Weight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integrating the common weight gains twice the scaling
dimension in the radius of the original disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Focus

open Critical Filter MeasureTheory Real Set
open Critical.Interaction (radius)
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (future)
open Planar.Recovery.Plane.Footprint (planeLift)
open Disk (pole circle_pos turn factor turn_radius factor_pos centre_pos)
open Inversion (denominator denominator_pos density density_eq)
open scoped Topology ContDiff

variable {R Δ d A : ℝ} {x : Point 2} {F : Point 2 → ℝ}

def mass (A Δ : ℝ) := A * 6^(3-Δ) * ∫ x, Sphere.weight (3-Δ) x

theorem scale (hR : 0 < R) (A Δ : ℝ) :
    (R^2)^3 * (A*(6/R^2)^(3-Δ)) = A * 6^(3-Δ) * R^(2*Δ) := by
  have hp : 0 < R^2 := by positivity
  have he : R^(2*Δ) = (R^2)^Δ := by rw [← rpow_natCast_mul hR.le,Nat.cast_ofNat]
  rw [he,div_rpow (by norm_num : (0:ℝ) ≤ 6) hp.le,rpow_sub hp,rpow_ofNat]
  field_simp

theorem cut_mass (hR : 0 < R) (hr : R ≤ 1) (hd : Δ < 1)
    (h : Upper (3-Δ) A F) (hA : 0 ≤ A)
    {B : ℝ} (k : Upper (3-Δ) B (source R (3-Δ) F)) (n : ℕ) :
    (∫ x, k.cut n x) ≤ mass A Δ * R^(2*Δ) := by
  let C := (R^2)^3 * (A*(6/R^2)^(3-Δ))
  have hw : Integrable (Sphere.weight (3-Δ)) := Sphere.weight_integrable (by linarith only [hd])
  rw [Stress.WardFlux.integral_scale_shift (k.cut n) (planeLift (pole R)) (sq_pos_of_pos hR)]
  refine (integral_mono_of_nonneg ?_ (hw.const_mul C) (.of_forall fun z => ?_)).trans_eq ?_
  · exact .of_forall fun z => mul_nonneg (by positivity) ((k.exhaust.window n).2 _)
  · change (R^2)^3 * k.cut n (affine R z) ≤ C * Sphere.weight (3-Δ) z
    unfold C
    rw [Upper.cut_apply,mul_assoc ((R^2)^3)]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (k.nonneg _) (curb_le n _)).trans
      (weighted hR hr (by linarith only [hd]) h hA z)) (by positivity)
  rw [integral_const_mul]
  unfold C mass
  rw [scale hR]
  ring

open Selection.Letter.Packet.Field.Plane (zeroMirror)
open Recovery.Strong.Magnetic (info)

variable {Q : FieldLaw 2} {c : ℝ} {hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ}
    {X : Lp ℝ 2 Q.toMeasure}

theorem reflected (ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure)
    (hr : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)
    (hΔ : Δ ∈ Ioo (0:ℝ) 1) (hR : 0 < R) (hr' : R ≤ 1) (h : Upper (3-Δ) A F)
    (hA : 0 ≤ A) (he : Outside R F)
    (hX : DensityReads hu (future.indicator (source R (3-Δ) F)) X) :
    AEStronglyMeasurable[info future] (⇑(Quarter.turn ht hr X)) Q.toMeasure ∧
    Quarter.reflection (Quarter.turn ht hr X) ≤ (2*mass A Δ)^2 * R^(2*Δ) := by
  have k := upper hR (by linarith only [hΔ.2] : 0 ≤ 3-Δ) h hA
  obtain ⟨hm,hv⟩ := Prism.limits ht hr hΔ hR k hX (fun _ hx => gap hR he hx)
    (cut_mass hR hr' hΔ.2 h hA k)
  refine ⟨hm,hv.trans_eq ?_⟩
  rw [neg_mul,rpow_neg hR.le]
  have hp := rpow_pos_of_pos hR (2*Δ)
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Focus
