module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Strip.Shift
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! If a fixed number of vanishing shifts of a bounded mask
cancel pointwise, the mask pairs to zero with any fixed density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Strip

open Filter MeasureTheory
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddRightInvariant] [IsLocallyFiniteMeasure μ]
    [μ.InnerRegularCompactLTTop] {F : E → ℝ} {v : ℕ → E}

variable {G : ℕ → E → ℝ} {C : ℝ} {L : ℕ} {u : ℕ → ℕ → E}

theorem cancel (hi : Integrable F μ) (hg : ∀ n, Continuous (G n))
    (hb : ∀ n x, |G n x| ≤ C) (hl : 0 < L)
    (hu : ∀ k, Tendsto (u k) atTop (𝓝 0))
    (hz : ∀ x, ∀ᶠ n in atTop, ∑ k ∈ Finset.range L, G n (x + u k n) = 0) :
    Tendsto (fun n => ∫ x, F x * G n x ∂μ) atTop (𝓝 0) := by
  let r := Finset.range L
  let H n x := ∑ k ∈ r, F x * G n (x + u k n)
  have hj (n k) : Integrable (fun x => F x * G n (x + u k n)) μ :=
    hi.mul_bdd ((hg n).comp (continuous_id.add continuous_const)).aestronglyMeasurable
      (c := C) (.of_forall fun x => (Real.norm_eq_abs _).trans_le (hb n _))
  have hh : Tendsto (fun n => ∫ x, H n x ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero E ℝ (μ := μ)]
    refine tendsto_integral_of_dominated_convergence (fun x => ∑ _ ∈ r, |F x| * C)
      (fun n => (integrable_finsetSum _ fun k _ => hj n k).aestronglyMeasurable)
      (integrable_finsetSum _ fun _ _ => hi.abs.mul_const C)
      (fun n => .of_forall fun x => ?_) (.of_forall fun x => ?_)
    · rw [Real.norm_eq_abs]
      exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun k _ =>
        (abs_mul ..).trans_le (mul_le_mul_of_nonneg_left (hb n _) (abs_nonneg _)))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hz x] with n hn
    show 0 = ∑ k ∈ Finset.range L, F x * G n (x + u k n)
    rw [← Finset.mul_sum,hn,mul_zero]
  have ht := (tendsto_finsetSum r fun k _ => mask_shift hi hg hb (hu k)).add hh
  have hp : (L:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
  have he := ht.div_const (L:ℝ)
  simp only [Finset.sum_const_zero,add_zero,zero_div] at he
  refine he.congr fun n => ?_
  simp only [Finset.sum_sub_distrib,H,integral_finsetSum r fun k _ => hj n k,
    sub_add_cancel,r,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Strip
end
