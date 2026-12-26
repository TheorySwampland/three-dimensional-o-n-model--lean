module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Lower.Scale
import Mathlib.Tactic.FieldSimp

/-! In the cube of radius 64R, a layer within 2R of the face admits a
gradient bound in units of g(3R). On every deeper layer the reflected
leg itself is at most g(3R). -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Lower

open MeasureTheory NonGaussian Threshold Bridge.Prediction
open Scaling.Endpoint (power mirror mirror_coord mirror_adjacent layer layer_lower mirror_norm)
open StatisticalMechanics.Directional (adjacent)
open StatisticalMechanics.PhaseDiagram (abs_spinTwoPoint_le_one)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {R : ℕ} {x y : Site}

theorem origin (hν : IsFreeBoundaryState betaChi ν) (R : ℕ) (e : Side) :
    twoPoint ν (mirror (64 * R) e 0) ≤ axial ν (3 * R) := by
  refine (twoPoint_le_axial hν _ e.1).trans (axial_antitone hν ?_)
  have h := mirror_coord (64 * R) e 0
  simp only [sub_zero, level, Pi.zero_apply, zero_add] at h
  rw [h]
  split <;> omega

theorem reflected_leg (hν : IsFreeBoundaryState betaChi ν) (hR : 0 < R) (e : Side)
    (hx : x ∈ box (64 * R)) (hy : y ∈ adjacent x) (hk : layer (64 * R) e x + 1 ≤ 2 * R) :
    twoPoint ν (mirror (64 * R) e y - y) ≤
      axialFactor * prefixMaximum ν R / power (layer (64 * R) e x + 1) := by
  by_cases h : layer (64 * R) e x = 0
  · rw [h]
    simp only [power, zero_add, Nat.cast_one, Real.sqrt_one, mul_one, div_one]
    exact (le_abs_self _).trans ((abs_spinTwoPoint_le_one ν _).trans
      (one_le_mul_of_one_le_of_one_le axialFactor_ge_one (one_le_prefixMaximum hν hR)))
  refine (twoPoint_le_axial hν _ e.1).trans ((axial_antitone hν ?_).trans
    (axial_bound hν hR (by omega) (by omega)))
  exact le_trans (by omega) (mirror_adjacent e hx hy)

/-- Displacement in the normal direction divided by the macroscopic
radius. Keep the axial reading instead of applying a box upper bound. -/
theorem gradient (hν : IsFreeBoundaryState betaChi ν) (hR : 0 < R) (e : Side)
    (hx : x ∈ box (64 * R)) (hk : layer (64 * R) e x + 1 ≤ 2 * R) :
    twoPoint ν x - twoPoint ν (mirror (64 * R) e x) ≤
      10 * ((layer (64 * R) e x : ℝ) + 1) * (axial ν (3 * R) / R) := by
  have hp : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  have hM (y : Site) (hy : ((4 * R : ℕ) : ℝ) ≤ dist y 0) : twoPoint ν y ≤ axial ν (3 * R) := by
    apply twoPoint_le_axial_of_notMem hν
    rw [dist_zero_right] at hy
    have hlt : ((3 * R : ℕ) : ℝ) < ((4 * R : ℕ) : ℝ) := Nat.cast_lt.mpr (by omega)
    exact fun he => (hlt.trans_le hy).not_ge (Critical.mem_box_norm.mp he)
  have hs : 4 * ((4 * R : ℕ) : ℝ) + 10 * dist (mirror (64 * R) e x - x) 0 ≤ dist x 0 := by
    rw [dist_zero_right, dist_zero_right, mirror_norm e hx]
    have hl := layer_lower e hx
    have hd := Nat.cast_le (α := ℝ) |>.mpr hk
    push_cast at hl hd ⊢
    linarith only [hl, hd, hp]
  obtain ⟨hr, hsym, _⟩ := reflected hν
  have h := Critical.spinTwoPoint_displacement hr hsym (twoPoint_nonneg hν)
    (axial_nonneg hν _) hM hs
  rw [add_sub_cancel, abs_sub_comm, dist_zero_right, mirror_norm e hx] at h
  refine ((le_abs_self _).trans h).trans ?_
  rw [← mul_assoc, show (5 : ℝ) * 2 = 10 by norm_num]
  refine mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (axial_nonneg hν _) hp ?_) (by positivity)
  push_cast
  linarith

theorem edge (hν : IsFreeBoundaryState betaChi ν) (hR : 0 < R) (e : Side)
    (hx : x ∈ box (64 * R)) (hy : y ∈ adjacent x) :
    (twoPoint ν x - twoPoint ν (mirror (64 * R) e x)) *
      twoPoint ν (mirror (64 * R) e y - y) ≤
      axial ν (3 * R) * twoPoint ν x +
        (10 * axialFactor * prefixMaximum ν R * axial ν (3 * R) / R) *
          (√((layer (64 * R) e x : ℝ) + 1))⁻¹ := by
  have hp : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  have hu := zero_lt_one.trans_le (one_le_prefixMaximum hν hR)
  have ha := axial_nonneg hν (3 * R)
  have hb := axialFactor_pos
  have hg := twoPoint_nonneg hν x
  have hm := twoPoint_nonneg hν (mirror (64 * R) e y - y)
  by_cases hk : layer (64 * R) e x + 1 ≤ 2 * R
  · refine le_add_of_nonneg_of_le (mul_nonneg ha hg) ?_
    refine (mul_le_mul (gradient hν hR e hx hk)
      (reflected_leg hν hR e hx hy hk) hm (by positivity)).trans_eq ?_
    simp only [power, Nat.cast_add, Nat.cast_one]
    field_simp
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  rw [mul_comm _ (twoPoint ν x)]
  have hfar := (twoPoint_le_axial hν (mirror (64 * R) e y - y) e.1).trans
    (axial_antitone hν ((show 3 * R ≤ 2 * layer (64 * R) e x by omega).trans
      (mirror_adjacent e hx hy)))
  exact mul_le_mul (sub_le_self _ (twoPoint_nonneg hν _)) hfar hm hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Lower
