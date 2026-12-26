module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Sample.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Distance
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Window.Point
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification.Magnetic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Use the larger of the axial covariance and a fixed multiple of the
box density. On the prescribed records the axial term wins, while on
every mesh the resulting unit remains comparable to the box unit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Sample

open Critical NonGaussian Threshold Filter
open Scaling.Collision (UnitFn SeparatedBound)
open Harmonic.Magnetic (mesh)

variable {ν : History.State} {E : Set ℕ} {η : ℝ} {z : UnitFn}

theorem exists_calibrated (hν : IsFreeBoundaryState betaChi ν) (hr : Length.Rich ν η E) :
    ∃ z, Calibrated ν z E := by
  obtain ⟨κ,hκ,hl⟩ := Qualification.lower_at_record hν
    (show 0 < 1 + η from add_pos zero_lt_one hr.positive) 1
  let w (r : ℕ) := max (κ * boxDensity ν r) (axial ν r)
  have hw (r : ℕ) : 0 < w r := (axial_pos hν r).trans_le (le_max_right ..)
  let z : UnitFn := fun a =>
    ⟨(Real.sqrt (w (meshRadius a)))⁻¹, inv_pos.mpr (Real.sqrt_pos.mpr (hw _))⟩
  have hz (a : Spacing) : (z a).val ^ 2 = (w (meshRadius a))⁻¹ := by
    simp only [z,inv_pow,Real.sq_sqrt (hw _).le]
  refine ⟨z,hν,?_,?_⟩
  · let C := max (max 1 κ⁻¹) (max κ pointDecayConstant)
    have hC : 1 ≤ C := (le_max_left _ _).trans (le_max_left ..)
    have hK : κ⁻¹ ≤ C := (le_max_right _ _).trans (le_max_left ..)
    refine ⟨C,hC,fun a => ?_⟩
    rw [hz]
    constructor
    · rw [le_inv_mul_iff₀ (hw _), ← div_eq_mul_inv, div_le_iff₀ (zero_lt_one.trans_le hC),
        mul_comm (boxDensity ν _)]
      have hd := (boxDensity_pos hν (meshRadius_pos a)).le
      refine max_le (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right ..)) hd) ?_
      have hax := axial_upper hν (meshRadius_pos a)
      rw [mul_div_assoc] at hax
      exact hax.trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right ..)) hd)
    · refine le_trans ?_ hK
      rw [inv_mul_le_iff₀ (hw _), ← div_eq_mul_inv, le_div_iff₀ hκ, mul_comm]
      exact le_max_left ..
  · refine Eventually.of_forall fun n hn => ?_
    have h := hl n (hr.selected n hn)
    rw [one_mul] at h
    rw [hz, Harmonic.Magnetic.radius]
    unfold w
    rw [max_eq_right h, inv_mul_cancel₀ (axial_pos hν _).ne']

theorem Calibrated.separated (hz : Calibrated ν z E) : SeparatedBound ν z := by
  obtain ⟨C,hC,hb⟩ := hz.bound
  refine ⟨hz.free,fun t ht => ?_⟩
  obtain ⟨M,hM⟩ := exists_nat_gt (2 / t)
  have hpos : 0 < (M : ℝ) := (by positivity : 0 < 2 / t).trans hM
  have hm : 1 ≤ (M : ℝ) * (t/2) := by linarith only [(div_lt_iff₀ ht).mp hM]
  have hd := pointDecayConstant_pos
  have hc := zero_lt_one.trans_le hC
  refine ⟨pointDecayConstant * (M : ℝ)^3 * C, by positivity, ?_⟩
  filter_upwards [Scaling.tendsto_spacing_zero.eventually_le_const zero_lt_one,
    Scaling.tendsto_spacing_zero.eventually_le_const (half_pos ht)] with a ha ha' x hx
  have hfar : t / 2 ≤ a.val * ‖x‖ := by linarith only [ha', hx]
  have hR : (meshRadius a : ℝ) ≤ M * ‖x‖ := by
    apply le_of_mul_le_mul_right _ a.property
    refine (meshRadius_mul_le_one ha).trans (hm.trans ?_)
    rw [mul_assoc, mul_comm ‖x‖]
    exact mul_le_mul_of_nonneg_left hfar hpos.le
  have he := twoPoint_le_density hz.free (meshRadius_pos a) (Nat.cast_pos.mp hpos) hR
  refine (mul_le_mul_of_nonneg_left he (sq_nonneg (z a).val)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hb a).2 (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Sample
