module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Active
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Mean
import Mathlib.Tactic.Ring

/-! Compare an axial squared amplitude with the mass in an inner
cube, and pay for the complementary half-shell at the inner radius.
The comparison uses mirror order at the temperature of the row. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving

open NonGaussian StatisticalMechanics.PhaseDiagram
open NonGaussian.Qualification (amplitude)
open Thermal.Length

variable {β : ℝ} {r : ℕ}

local notation "ν" => XY.freeState β

private theorem square (hb : β ∈ Set.Icc (betaChi/2) betaChi) (r : ℕ) :
    amplitude ν r ^ 2 = Charge.axial ν r :=
  Real.sq_sqrt ((Return.Active.of_mem (in_band hb)).kernel_pos _).le

theorem lower_mass (hb : β ∈ Set.Icc (betaChi/2) betaChi) (r : ℕ) :
    (r:ℝ)^3 * amplitude ν r ^ 2 ≤ 125 * Charge.mass ν r := by
  have ha := Return.Active.of_mem (in_band hb)
  have hs := Finset.sum_le_sum (s := box (r/3)) (f := fun _ => Charge.axial ν r)
    (g := Charge.kernel ν) fun x hx =>
      ha.kernel_order.axis_le ((Charge.Cube.l1_le hx).trans (by omega))
  rw [Finset.sum_const,nsmul_eq_mul] at hs
  have hc : (r:ℝ)^3 ≤ 125 * ((box (r/3)).card : ℝ) := by
    rw [Pressure.box_card]
    exact_mod_cast (show r^3 ≤ 125 * (2*(r/3)+1)^3 by
      rw [show (125:ℕ) = 5^3 by decide,← mul_pow]
      exact Nat.pow_le_pow_left (by omega) _)
  have hm : Charge.mass ν (r/3) ≤ Charge.mass ν r :=
    Finset.sum_le_sum_of_subset_of_nonneg (Critical.Cut.box_subset (by omega))
      fun x _ _ => (ha.kernel_pos x).le
  rw [← square hb r] at hs
  refine (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hs.trans hm) (by norm_num)

theorem shell_mass (hb : β ∈ Set.Icc (betaChi/2) betaChi) (hr : 2 ≤ r) :
    Charge.mass ν r ≤ Charge.mass ν (r/2) +
      729 * ((↑(r/2:ℕ):ℝ)^3 * amplitude ν (r/2)^2) := by
  have ha := Return.Active.of_mem (in_band hb)
  have hs := Finset.sum_sdiff (f := Charge.kernel ν)
    (Critical.Cut.box_subset (show r/2 ≤ r by omega))
  change ∑ x ∈ box r \ box (r/2), Charge.kernel ν x + Charge.mass ν (r/2) =
    Charge.mass ν r at hs
  have hc : ((box r).card : ℝ) ≤ 729 * (↑(r/2:ℕ):ℝ)^3 := by
    rw [Pressure.box_card]
    exact_mod_cast (show (2*r+1)^3 ≤ 729 * (r/2)^3 by
      rw [show (729:ℕ) = 9^3 by decide,← mul_pow]
      exact Nat.pow_le_pow_left (by omega) _)
  rw [← hs,add_comm,← mul_assoc]
  refine add_le_add le_rfl ?_
  refine (Finset.sum_le_card_nsmul _ _ (amplitude ν (r/2)^2) ?_).trans ?_
  · intro x hx
    rw [square hb]
    apply ha.kernel_order.le_axis
    exact le_of_not_ge (fun h => (Finset.mem_sdiff.mp hx).2 (Critical.mem_box_norm.mpr h))
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)).trans hc) (sq_nonneg _)

theorem initial_mass (hb : β ∈ Set.Icc (betaChi/2) betaChi) :
    Charge.mass ν 1 ≤ 27 := by
  have ha := Return.Active.of_mem (in_band hb)
  refine (Finset.sum_le_card_nsmul (box 1) (Charge.kernel ν) 1 ?_).trans ?_
  · intro x _
    have h := ha.kernel_order.le_axis (v := 0) (x := x) (by simp)
    simpa using h
  · norm_num [nsmul_eq_mul,Pressure.box_card]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving
