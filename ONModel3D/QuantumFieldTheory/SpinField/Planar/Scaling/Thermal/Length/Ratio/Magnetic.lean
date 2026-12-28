module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Basic
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Cube
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Interior

/-! Fixed-multiple lower estimates follow from the single axial
lower estimate at the cutoff. Extending by log convexity avoids using
any hypothesis on the susceptibility at a larger scale. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

open StatisticalMechanics.PhaseDiagram
open Critical (pointDecayConstant pointDecayConstant_pos)
open Critical.Drop (axial)
open NonGaussian (betaChi twoPoint)
open NonGaussian.Threshold (betaChi_pos)
open Collision.Fusion (A)

variable {D c : ℝ}

theorem Density.magnetic_lower (hc : 0 < c) (hd : Density D c) (L : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (β : Band) (j : ℕ), (2:ℝ)^j * m β ≤ D →
      ∀ x ∈ box (L * 2^j), A (XY.freeState β) (2^j) ≤ K * twoPoint (XY.freeState β) x := by
  have hC := pointDecayConstant_pos
  obtain ⟨k,hk,h⟩ := Record.Axis.regular_propagate hc
    (show 0 < pointDecayConstant * (2:ℝ)^3 by positivity) (3*L*2)
  let d := axial (XY.freeState (betaChi / 2)) (3*L)
  have h₀ := half_pos betaChi_pos
  have hd' : 0 < d := free_axial_pos h₀ _
  let H := X betaChi 1 / d
  refine ⟨max k⁻¹ H,(inv_pos.mpr hk).trans_le (le_max_left ..),fun β j hw x hx => ?_⟩
  have hβ := in_band β.property
  have ha := Return.Active.band β
  have haxis : axial (XY.freeState β) (3 * (L * 2^j)) ≤ twoPoint (XY.freeState β) x :=
    ha.magnetic_order.axis_le (NonGaussian.Charge.Cube.l1_le hx)
  cases j with
  | zero =>
    rw [pow_zero,mul_one] at haxis
    rw [pow_zero,A,Nat.cast_one,one_pow,div_one]
    have hm : X (β:ℝ) 1 ≤ X betaChi 1 :=
      Finset.sum_le_sum fun z _ => Threshold.free_twoPoint_mono hβ.1.le hβ.2 z
    have hl : d ≤ twoPoint (XY.freeState β) x :=
      (Threshold.free_twoPoint_mono h₀.le β.property.1 _).trans haxis
    refine hm.trans ((le_of_eq (div_mul_cancel₀ (X betaChi 1) hd'.ne').symm).trans ?_)
    exact mul_le_mul (le_max_right _ _) hl hd'.le ((inv_pos.mpr hk).le.trans (le_max_left ..))
  | succ j =>
    have hl := hd β β.property (2^(j+1)) (one_le_pow₀ one_le_two)
      (by simpa only [Nat.cast_pow,Nat.cast_two] using hw)
    have hu : axial (XY.freeState β) (2^j) ≤
        pointDecayConstant * (2:ℝ)^3 * A (XY.freeState β) (2^(j+1)) := by
      have hh := Record.Axis.inner_upper ha.regular
        (r := 2^j) (R := 2^(j+1)) (K := 2) (one_le_pow₀ one_le_two)
        (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)) (by rw [pow_succ'])
      rw [Nat.cast_two] at hh
      exact hh
    have hh := h ha.regular (one_le_pow₀ one_le_two) (ha.A_pos (by positivity)) hu
      (by rw [pow_succ' 2 j] at hl ⊢; exact hl)
    rw [show 3*L*2 * 2^j = 3 * (L * 2^(j+1)) by ring] at hh
    exact ((le_inv_mul_iff₀ hk).mpr (hh.trans haxis)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (ha.twoPoint_nonneg x))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
