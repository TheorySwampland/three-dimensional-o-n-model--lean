module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Bound
import Mathlib.Tactic.Linarith

/-! Stop a bounded projection at a fixed height. On its upper level set the weighted quadratic cost passes to the next scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product

open Filter Finset MeasureTheory
open scoped Classical

variable {Ω I : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y Z W : Ω → ℝ} {a b : ℝ}

def flag (B : ℝ) (X : Ω → ℝ) (ω : Ω) : ℝ :=
  if B < |X ω| then 1 else 0

omit [MeasurableSpace Ω] in
theorem flag_nonneg (B : ℝ) (X : Ω → ℝ) (ω : Ω) : 0 ≤ flag B X ω := by
  unfold flag
  split <;> simp

omit [MeasurableSpace Ω] in
theorem flag_measurable {m : MeasurableSpace Ω} (h : Measurable[m] X) (B : ℝ) :
    Measurable[m] (flag B X) :=
  by
  unfold flag
  simp only [← Real.norm_eq_abs]
  exact Measurable.ite (measurableSet_lt measurable_const h.norm) measurable_const measurable_const

theorem Capped.flagged (hX : Capped μ X) (B : ℝ) : Capped μ (flag B X) := by
  refine ⟨flag_measurable hX.1 B,1,.of_forall fun ω => ?_⟩
  unfold flag
  split <;> simp

variable [IsFiniteMeasure μ]

theorem weighted (hX : Capped μ X) (hY : Capped μ Y) (hW : Capped μ W)
    (hw : 0 ≤ᵐ[μ] W)
    (h : (∫ ω, W ω * X ω * X ω ∂μ) = ∫ ω, W ω * X ω * (a * Y ω) ∂μ) :
    (∫ ω, W ω * X ω ^ 2 ∂μ) ≤ a^2 * ∫ ω, W ω * Y ω ^ 2 ∂μ := by
  have hu := (hW.mul hX.square).integrable
  have hv := (hW.mul hY.square).integrable
  have h₁ := integral_mono_ae (((hW.mul hX).mul (hY.scale a)).integrable.const_mul 2)
    (hu.add (hv.const_mul (a^2))) (by
      filter_upwards [hw] with ω hω
      simp only [Pi.mul_apply,Pi.pow_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      have he := mul_nonneg hω (sq_nonneg (X ω - a*Y ω))
      linarith only [he])
  simp only [Pi.add_apply,integral_const_mul,integral_add hu (hv.const_mul (a^2))] at h₁
  simp only [Pi.mul_apply,Pi.pow_apply,Pi.smul_apply,smul_eq_mul] at h₁
  simp only [mul_assoc,← sq] at h
  simp only [mul_assoc] at h₁ ⊢
  linarith only [h₁,h]

theorem cut (hX : Capped μ X) (hY : Capped μ Y) (hW : Capped μ W)
    (hw : 0 ≤ᵐ[μ] W)
    (h : (∫ ω, W ω * flag b X ω * X ω * X ω ∂μ) =
      ∫ ω, W ω * flag b X ω * X ω * (a * Y ω) ∂μ) :
    (∫ ω, W ω * X ω ^ 2 ∂μ) ≤ b^2 * (∫ ω, W ω ∂μ) +
      a^2 * ∫ ω, W ω * flag b X ω * Y ω ^ 2 ∂μ := by
  have hZ := hW.mul (hX.flagged b)
  have hs := weighted hX hY hZ
    (hw.mono fun ω hω => mul_nonneg hω (flag_nonneg ..)) h
  refine le_trans ?_ (add_le_add le_rfl hs)
  have hv : Integrable (fun ω => (W * flag b X) ω * X ω ^ 2) μ := (hZ.mul hX.square).integrable
  rw [← integral_const_mul,← integral_add (hW.integrable.const_mul _) hv]
  apply integral_mono_ae (hW.mul hX.square).integrable
    ((hW.integrable.const_mul _).add (hZ.mul hX.square).integrable)
  filter_upwards [hw] with ω hω
  simp only [Pi.mul_apply,Pi.pow_apply,Pi.add_apply,flag]
  split
  · rw [mul_one]
    exact le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) hω)
  next he =>
    rw [mul_zero,zero_mul,add_zero,mul_comm (b^2)]
    exact mul_le_mul_of_nonneg_left (by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (le_of_not_gt he) _) hω

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
