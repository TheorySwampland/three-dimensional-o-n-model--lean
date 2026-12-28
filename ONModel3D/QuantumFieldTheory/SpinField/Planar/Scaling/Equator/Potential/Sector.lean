module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Pair
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith

/-! Mean and endpoint angular readings on the same physical sector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

variable {M U : ℝ → ℝ → ℝ → ℝ} {B : ℝ} {x y a b : ℝ}

/-- At a fixed pair of physical radii, M is the mean of the genuine
angular reading U up to the indicated aperture. -/
structure Sector (M U : ℝ → ℝ → ℝ → ℝ) (B : ℝ) : Prop where
  positive : 0 < B
  monotone : ∀ x y, MonotoneOn (fun u => U u x y) (Ioc 0 B)
  integrable : ∀ x y, IntervalIntegrable (fun u => U u x y) volume 0 B
  mean : ∀ b ∈ Ioc 0 B, ∀ x y, b * M b x y = ∫ u in (0 : ℝ)..b, U u x y

namespace Sector

variable (h : Sector M U B)

include h

private theorem interval (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ B) (x y : ℝ) :
    IntervalIntegrable (fun u => U u x y) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le h.positive.le).mp
    (h.integrable x y)).mono_set (Ioc_subset_Ioc ha hb)

theorem lower (hb : b ∈ Ioc 0 B) (x y : ℝ) : M b x y ≤ U b x y := by
  have ht := intervalIntegral.integral_mono_on_of_le_Ioo hb.1.le
    (h.interval le_rfl hb.1.le hb.2 x y) (intervalIntegrable_const (c := U b x y))
    (fun u hu => h.monotone x y ⟨hu.1, hu.2.le.trans hb.2⟩ hb hu.2.le)
  rw [← h.mean b hb, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at ht
  exact le_of_mul_le_mul_left ht hb.1

private theorem difference (ha : a ∈ Ioc 0 B) (hb : b ∈ Ioc 0 B)
    (hab : a ≤ b) (x y : ℝ) :
    (b - a) * U a x y ≤ b * M b x y - a * M a x y := by
  have hi := h.interval ha.1.le hab hb.2 x y
  have ht := intervalIntegral.integral_mono_on hab (intervalIntegrable_const (c := U a x y)) hi
    (fun u hu => h.monotone x y ha ⟨ha.1.trans_le hu.1, hu.2.trans hb.2⟩ hu.1)
  rw [intervalIntegral.integral_const, smul_eq_mul] at ht
  rw [h.mean b hb, h.mean a ha,
    ← intervalIntegral.integral_add_adjacent_intervals (h.interval le_rfl ha.1.le ha.2 x y) hi,
    add_sub_cancel_left]
  exact ht

theorem order (x y : ℝ) : MonotoneOn (fun b => M b x y) (Ioc 0 B) := by
  intro a ha b hb hab
  have hm := mul_le_mul_of_nonneg_left (h.lower ha x y) (sub_nonneg.mpr hab)
  apply le_of_mul_le_mul_left _ hb.1
  linarith only [hm, h.difference ha hb hab x y]

theorem upper (ha : 0 < a) (hb : 2 * a ≤ B) (x y : ℝ) :
    U a x y ≤ 2 * M (2 * a) x y - M a x y := by
  have hab : a ≤ 2 * a := by linarith only [ha]
  have ht := h.difference ⟨ha, hab.trans hb⟩ ⟨ha.trans_le hab, hb⟩ hab x y
  apply le_of_mul_le_mul_left _ ha
  linarith only [ht]

end Sector

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
