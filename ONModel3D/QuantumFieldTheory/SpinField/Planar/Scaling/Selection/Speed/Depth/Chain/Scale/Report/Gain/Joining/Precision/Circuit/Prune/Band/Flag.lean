module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest.Bound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Normalize a test for an exceptionally large positive prediction by its first moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product

open MeasureTheory Filter
open Chain.Scale.Report.Gain.Joining.Precision
open Forest (value)
open scoped Classical

variable {Ω : Type} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} {H X : Ω → ℝ} {b M ε : ℝ}

omit m₀ in
theorem flag_upper (b : ℝ) (X : Ω → ℝ) (ω : Ω) : flag b X ω ≤ 1 := by
  unfold flag
  split <;> simp

theorem mem_flag_mul (h : MemLp H 2 μ) (hx : Measurable X) (b : ℝ) :
    MemLp (H * flag b X) 2 μ := by
  refine h.of_le (h.aestronglyMeasurable.mul (flag_measurable hx b).aestronglyMeasurable)
    (Eventually.of_forall fun ω => ?_)
  rw [Pi.mul_apply,norm_mul,Real.norm_of_nonneg (flag_nonneg ..)]
  exact mul_le_of_le_one_right (norm_nonneg _) (flag_upper ..)

variable [IsFiniteMeasure μ]

theorem flag_rare (hx : Measurable X) (hi : Integrable X μ) (hn : 0 ≤ᵐ[μ] X)
    (hm : value μ X ≤ M) (he : 0 < ε) :
    value μ (flag (M/ε) X) ≤ ε := by
  have h₀ : 0 ≤ value μ X := integral_nonneg_of_ae hn
  rcases (h₀.trans hm).eq_or_lt with hM | hM
  · have hz := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp (le_antisymm (hm.trans_eq hM.symm) h₀)
    have ht : flag (M/ε) X =ᵐ[μ] 0 := by
      filter_upwards [hz] with ω hw
      simp [flag,hw,← hM]
    rw [value,integral_congr_ae ht]
    simpa only [Pi.zero_apply,integral_zero] using he.le
  have hb := div_pos hM he
  have hc : Capped μ (flag (M/ε) X) :=
    ⟨flag_measurable hx _,1,.of_forall fun ω => by
      rw [abs_of_nonneg (flag_nonneg ..)]
      exact flag_upper ..⟩
  apply le_of_mul_le_mul_left _ hb
  rw [value,← integral_const_mul,div_mul_cancel₀ _ he.ne']
  refine le_trans (integral_mono_ae (hc.integrable.const_mul _) hi ?_) hm
  filter_upwards [hn] with ω hω
  change 0 ≤ X ω at hω
  change M/ε * flag _ X ω ≤ _
  rw [flag,abs_of_nonneg hω]
  split_ifs with h
  · exact (mul_one _).le.trans h.le
  · exact (mul_zero _).le.trans hω

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
