module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Normalization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Both directions of the comparison are needed on the original rows.
The unit axial moment fixes a lower bound in box units. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Smooth

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open Length (input)
open scoped Topology

variable {S : LatticeFamily} {P : FieldLaw 2} {a z : ℕ → Spacing} {b : ℕ → Length.Band}
    {η c C : ℝ}

theorem units (h : Reheat.Realization S b a z P) (hg : Reheat.Growth η c C)
    (hη : 0 < η) (hc : 0 < c) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ᶠ i in atTop,
      (a i).val ^ 3 * (z i).val ≤ A * Critical.amplitude (XY.freeState (b i)) (meshRadius (a i)) ∧
      Critical.amplitude (XY.freeState (b i)) (meshRadius (a i)) ≤ B * (a i).val ^ 3 * (z i).val := by
  obtain ⟨D,hD,hb⟩ := hg.bound hη hc S
  let L := gridDecayConstant * ((1/2 : ℝ)⁻¹ ^ 3 + (1/2 : ℝ)⁻¹)
  have hL : 0 < L := by
    have := gridDecayConstant_pos
    unfold L
    positivity
  refine ⟨Real.sqrt D,Real.sqrt (2*L),by positivity,by positivity,?_⟩
  filter_upwards [hb b a z P h,h.unit.eventually_const_le (by norm_num : (1:ℝ)/2 < 1)] with i hi hu
  obtain ⟨hv,hv'⟩ := hi
  let w := varianceUnit _ hv.positive.twoPoint_nonneg (a i)
  have hw : 0 < w.val := w.property
  have hz : 0 < (z i).val := (z i).property
  rw [← cell_volume_mul_unit hv.positive.twoPoint_nonneg]
  constructor
  · rw [mul_left_comm (Real.sqrt D)]
    apply mul_le_mul_of_nonneg_left _ (pow_pos (a i).property 3).le
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hw.le)
    rw [mul_pow,Real.sq_sqrt hD.le]
    exact hv'
  rw [mul_assoc,mul_left_comm (Real.sqrt (2*L))]
  apply mul_le_mul_of_nonneg_left _ (pow_pos (a i).property 3).le
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hz.le)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  have hw' : w.val ^ 2 * Critical.Drop.axial (XY.freeState (b i)) (meshRadius (a i)) ≤ L :=
    Reheat.box_axial_le hv (by norm_num : (0:ℝ) < 1/2) (Reheat.half_le_radius _)
  linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg w.val),
    mul_le_mul_of_nonneg_right hw' (sq_nonneg (z i).val)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Smooth
end
