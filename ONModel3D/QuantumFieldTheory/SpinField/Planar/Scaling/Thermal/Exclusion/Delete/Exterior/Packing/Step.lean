module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Packing.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Packing.Price

/-! One insertion costs a constant times the number of available
slots, even when all radii are recomputed at the final configuration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Packing

open MeasureTheory Module
open scoped Classical ENNReal

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] {ν : Measure E}
    {S : Finset E} {c B A : ℝ} {M : ℕ}

def rate (c B : ℝ) (M : ℕ) := weight c ^ M * weight c * B

theorem rate_pos (hc : 0 < c) (hB : 0 < B) (M : ℕ) : 0 < rate c B M :=
  mul_pos (mul_pos (pow_pos (weight_pos hc) _) (weight_pos hc)) hB

theorem Budget.step (h : Budget ν S B) (hc : 0 < c) (hu : c ≤ 1) (hA : 0 ≤ A)
    (hm : ∀ y ∉ S, (shrinking S y).card ≤ M) :
    (∫⁻ y, if Admits c S y then ENNReal.ofReal (price (Insert.insert y S) * A) else 0 ∂ν) ≤
      ENNReal.ofReal (price S * (rate c B M * (S.card+1) * A)) := by
  let C := weight c ^ M * price S * A
  have hC : 0 ≤ C := mul_nonneg
    (mul_nonneg (pow_nonneg (weight_pos hc).le _) (price_pos _).le) hA
  have he : price S * (rate c B M * (S.card+1) * A) =
      C * ((c⁻¹)^3 * (B*(S.card+1))) := by
    unfold C rate weight
    ring
  rw [he,ENNReal.ofReal_mul hC]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.gap hc hu) (show 0 ≤ ENNReal.ofReal C from bot_le))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y => ?_
  split
  · rename_i hy
    rw [← ENNReal.ofReal_mul hC]
    refine ENNReal.ofReal_le_ofReal ?_
    exact (mul_le_mul_of_nonneg_right (price_step hc hu hy (hm y (hy.new hc))) hA).trans_eq
      (by unfold C; ring)
  simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Packing
