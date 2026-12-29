module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Patch.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Standard
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Convert the clock width to the raw charge-two amplitude.
History is used only below the moving magnetic cutoff. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Mesh

open StatisticalMechanics.PhaseDiagram
open NonGaussian (boxSum)
open NonGaussian.Qualification (amplitude)
open NonGaussian.NearLeg (width)

theorem regular (ht : Current.BoundedTwist) :
    ∃ B : ℝ, 0 < B ∧ ∀ (β : Length.Band) (R : ℕ), (R:ℝ) * m β ≤ 1 →
      NonGaussian.Charge.Regular (boxSum (XY.freeState β)) (3/2) B R := by
  obtain ⟨η,hη,c,hc,D,_,hg⟩ := Length.Remote.growth ht
  refine ⟨c⁻¹, inv_pos.mpr hc, ?_⟩
  intro β R hrm r hr hrR
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hR : 0 < (R:ℝ) := Nat.cast_pos.mpr (hr.trans hrR)
  have he := Real.rpow_le_rpow_of_exponent_ge (div_pos hr' hR)
    ((div_le_one hR).mpr (Nat.cast_le.mpr hrR))
    (le_add_of_nonneg_right hη.le :
      (3:ℝ)/2 ≤ 3/2 + η)
  exact (hg.history hc β.property hrm r hr hrR).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (inv_pos.mpr hc).le)
      ((Length.Return.Active.band β).boxSum_pos _).le)

theorem width_bound (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (β : Length.Band) (i : ℕ), (2:ℝ)^i * m β ≤ 1 →
      NonGaussian.Charge.Regular (amplitude (XY.freeState β)) (-(11/4)) C (2^i) ∧
      width (XY.freeState β) (11/4) i ≤ C * amplitude (XY.freeState β) (2^i) := by
  obtain ⟨B,hB,h⟩ := regular ht
  obtain ⟨C,hC,hc⟩ := Length.Marked.Transfer.uniform
    (α := 1/2) (ρ := 11/4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hB
  refine ⟨C,hC,fun β i hi => ?_⟩
  have hu := h β (2^i) (by simpa using hi)
  rw [show (3:ℝ)/2 = 1+1/2 by norm_num] at hu
  exact ⟨hc β i hu,(NonGaussian.Long.Range.dyadicWeight_le_weight _ _ _).trans
    ((NonGaussian.Long.Range.regular_iff_weight (by positivity)).mp (hc β i hu))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Mesh
