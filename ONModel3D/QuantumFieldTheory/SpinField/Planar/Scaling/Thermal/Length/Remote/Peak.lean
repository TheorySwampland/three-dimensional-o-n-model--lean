module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Witness.Deficit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Active
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Cube

/-! A peak at one dyadic radius controls the magnetic correlation
throughout each fixed multiple of its cube. The constant also covers
the bounded radii at the bottom of the row. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

open StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open Packing (density_pos)

theorem Weak.Peak.enlarged (L : ℕ) :
    ∃ d > (0:ℝ), ∀ b : Band, ∀ j : ℕ, Weak.Peak b j → ∀ x ∈ box (L*2^j),
      d * Packing.density b j ≤ spinTwoPoint (XY.freeState b) x := by
  obtain ⟨N,c,_,hc,he⟩ := Record.Axis.restricted_multiple (3*L) (p := 1) le_rfl
    (show 0 < (2:ℝ) by norm_num)
  let v := axial (XY.freeState (betaChi/2)) (3*L*N)
  have hp : 0 < v := free_axial_pos (half_pos betaChi_pos) _
  have hx := positive (show betaChi ∈ Set.Ioc 0 betaChi from ⟨betaChi_pos,le_rfl⟩) N
  refine ⟨min c (v/X betaChi N),lt_min hc (div_pos hp hx),fun b j h x hmem => ?_⟩
  have hb := in_band b.property
  have haxis : axial (XY.freeState b) (3*(L*2^j)) ≤ spinTwoPoint (XY.freeState b) x :=
    (Return.Active.band b).magnetic_order.axis_le (NonGaussian.Charge.Cube.l1_le hmem)
  rw [← mul_assoc] at haxis
  refine le_trans ?_ haxis
  rcases le_or_gt N (2^j) with hj|hj
  · exact (mul_le_mul_of_nonneg_right (min_le_left ..) (density_pos hb j).le).trans
      (he (free_regular hb) hj (h.regular hb))
  have hu : Packing.density b j ≤ X betaChi N :=
    (div_le_self (positive hb (2^j)).le
      (one_le_pow₀ (Nat.one_le_cast.mpr (one_le_pow₀ one_le_two)))).trans
      ((mono hb hj.le).trans (Finset.sum_le_sum fun x _ =>
        Threshold.free_twoPoint_mono hb.1.le hb.2 x))
  have hv : v ≤ axial (XY.freeState b) (3*L*2^j) :=
    (Threshold.free_twoPoint_mono (half_pos betaChi_pos).le b.property.1 _).trans
      ((free_regular hb).axial_antitone (Nat.mul_le_mul_left _ hj.le))
  exact ((mul_le_mul (min_le_right ..) hu (density_pos hb j).le (div_pos hp hx).le).trans_eq
    (div_mul_cancel₀ _ hx.ne')).trans hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
