module

public import ONModel3D.StatisticalMechanics.Susceptibility.Power.Box

/-! Split the field mass at a spatial scale. Inside the box use domination
by the zero-field function, and outside pay the full second moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Power

open PhaseDiagram
open PhaseDiagram.Decay.Radial (rad mem_box_iff)
open QuantumFieldTheory.SpinField.NonGaussian (betaChi)
open QuantumFieldTheory.SpinField.NonGaussian.Threshold (betaChi_pos)
open Stiffness.Slab (fieldKernel)
open Moment (X planar mass)

variable {h B K : ℝ}

abbrev kernel (h : ℝ) := fieldKernel betaChi (N := 2) 0 1 h

theorem kernel_nonneg (hh : 0 < h) (x : Site) : 0 ≤ kernel h x :=
  Kernel.nonneg le_rfl (by decide) betaChi_pos hh x

theorem in_box (hh : 0 < h) (r : ℕ) : ∑ x ∈ box r, kernel h x ≤ X r := by
  refine Finset.sum_le_sum fun x _ => ?_
  have hb := Kernel.le_zero (N := 2) (i := 0) (j := 1)
    le_rfl (by decide) (by decide) betaChi_pos hh x
  rw [← XY.freeState_eq_isotropic betaChi_pos.le (uniqueIsotropic_two betaChi_pos)] at hb
  change kernel h x ≤ spinTwoPoint (XY.freeState betaChi) x
  change kernel h x ≤ spinTwoPoint (XY.freeState betaChi) x / (2 : ℕ) at hb
  norm_num at hb
  linarith only [hb, kernel_nonneg hh x]

theorem mass_split (hh : 0 < h) {l : ℝ} (hl : 0 < l) {r : ℕ} (hr : l ≤ r) :
    mass h ≤ X r + planar betaChi h / (h^2 * l^2) := by
  let F (x : Site) := if x ∈ box r then kernel h x else 0
  have hF (x : Site) (hx : x ∉ box r) : F x = 0 := ite_eq_right hx
  have hsum : Summable F := summable_of_ne_finset_zero hF
  have hF' : ∑' x, F x ≤ X r := by
    rw [tsum_eq_sum hF]
    refine le_trans (le_of_eq ?_) (in_box hh r)
    exact Finset.sum_congr rfl fun x hx => ite_eq_left hx
  have ht : Summable (kernel h) := Kernel.summable le_rfl (by decide) betaChi_pos hh
  have hu : Summable fun x => (rad x : ℝ)^2 * kernel h x :=
    (Kernel.radius_limit le_rfl (by decide) betaChi_pos hh).1
  have h₁ : l^2 * mass h ≤ l^2 * (∑' x, F x) + Moment.radial (kernel h) := by
    change l^2 * (∑' x, kernel h x) ≤ l^2 * _ + ∑' x, (rad x : ℝ)^2 * kernel h x
    rw [← tsum_mul_left, ← tsum_mul_left, ← (hsum.mul_left (l^2)).tsum_add hu]
    refine (ht.mul_left (l^2)).tsum_le_tsum (fun x => ?_) ((hsum.mul_left _).add hu)
    by_cases hx : x ∈ box r
    · rw [show F x = kernel h x from ite_eq_left hx]
      exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (kernel_nonneg hh x))
    have hxr : (r : ℝ) ≤ rad x := by
      exact_mod_cast (lt_of_not_ge (mt mem_box_iff.mpr hx)).le
    rw [hF x hx, mul_zero, zero_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl.le (hr.trans hxr) 2)
      (kernel_nonneg hh x)
  refine le_trans ?_ (add_le_add hF' le_rfl)
  rw [← sub_le_iff_le_add', le_div_iff₀' (by positivity)]
  change _ ≤ h^2 * Moment.radial (kernel h)
  rw [mul_assoc, mul_sub]
  exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr h₁) (sq_nonneg _)

theorem mass_le (hB : 0 ≤ B) (hK : 0 < K)
    (hu : ∀ r : ℕ, 1 ≤ r → X r ≤ K * (r : ℝ)^B)
    (hh : 0 < h) {l : ℝ} (hl : 1 ≤ l) :
    mass h ≤ (K * (2:ℝ)^B) * l^B + planar betaChi h / (h^2 * l^2) := by
  have hp := zero_lt_one.trans_le hl
  have hr : 1 ≤ ⌈l⌉₊ := Nat.one_le_cast.mp (hl.trans (Nat.le_ceil l))
  have h₂ : (⌈l⌉₊ : ℝ) ≤ 2 * l := by linarith only [hl, Nat.ceil_lt_add_one hp.le]
  refine (mass_split hh hp (Nat.le_ceil l)).trans (add_le_add ((hu _ hr).trans ?_) le_rfl)
  rw [mul_assoc, ← Real.mul_rpow zero_le_two hp.le]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) h₂ hB) hK.le

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Power
end
