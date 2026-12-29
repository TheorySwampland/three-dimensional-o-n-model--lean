module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Strip.Translate
public import Mathlib.MeasureTheory.Group.Integral

/-! A uniformly bounded sequence of masks can be shifted by a
vanishing distance in its pairing with one fixed density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Strip

open Filter MeasureTheory
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddRightInvariant] [IsLocallyFiniteMeasure μ]
    [μ.InnerRegularCompactLTTop] {F : E → ℝ} {v : ℕ → E}

variable {G : ℕ → E → ℝ} {C : ℝ}

theorem mask_shift (hi : Integrable F μ) (hg : ∀ n, Continuous (G n))
    (hb : ∀ n x, |G n x| ≤ C) (hv : Tendsto v atTop (𝓝 0)) :
    Tendsto (fun n => (∫ x, F x * G n x ∂μ) - ∫ x, F x * G n (x + v n) ∂μ)
      atTop (𝓝 0) := by
  have ht := (moved hi hv).mul_const C
  rw [zero_mul] at ht
  refine squeeze_zero_norm' (.of_forall fun n => ?_) ht
  rw [← integral_add_right_eq_self (fun x => F x * G n x) (v n)]
  have hf : Integrable (fun x => F (x + v n)) μ :=
    (measurePreserving_add_right μ (v n)).integrable_comp_of_integrable hi
  have hc : Continuous (fun x => G n (x + v n)) := (hg n).comp (by fun_prop)
  have hu : ∀ᵐ x ∂μ, ‖G n (x + v n)‖ ≤ C :=
    .of_forall fun x => (Real.norm_eq_abs _).trans_le (hb n _)
  rw [← integral_sub (hf.mul_bdd hc.aestronglyMeasurable hu)
    (hi.mul_bdd hc.aestronglyMeasurable hu),← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono (((hf.mul_bdd hc.aestronglyMeasurable hu).sub
      (hi.mul_bdd hc.aestronglyMeasurable hu)).norm)
      ((hf.sub hi).abs.mul_const C) fun x => ?_)
  simp only [Real.norm_eq_abs,← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (hb n _) (abs_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Strip
end
