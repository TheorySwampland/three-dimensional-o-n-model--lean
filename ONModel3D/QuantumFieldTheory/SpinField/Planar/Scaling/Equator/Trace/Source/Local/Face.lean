module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Blur
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Edge

/-! Each lattice difference consumes one box average. A common
interior cancels exactly, even for a piecewise linear cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local

open Critical
open Difference (delta step)
open Selection.Observation.Estimate.Discrete.Change (edge core edge_card core_subset)
open Stress.Fixed.Construction.Displacement (step_mem negative_mem origin_mem)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)

variable {f : Site → ℝ} {B : ℝ} {v w : Site}

private theorem crop (r : ℕ) (hv : v ∈ box 1) (f : Site → ℝ) (y : Site) :
    blur r f (y + v) = ((box r).card : ℝ)⁻¹ *
      ((∑ z ∈ edge r v, f (y + z)) + ∑ z ∈ core r, f (y + z)) := by
  rw [blur, edge, Finset.sum_sdiff (core_subset hv r),
    Finset.sum_image (add_right_injective v).injOn]
  simp only [add_assoc]

theorem blur_step (r : ℕ) (hv : v ∈ box 1) (hw : w ∈ box 1)
    (hf : ∀ x, |f x| ≤ B) (y : Site) :
    |blur r f (y + v) - blur r f (y + w)| ≤ 12 / (2 * (r : ℝ) + 1) * B := by
  have hB := (abs_nonneg _).trans (hf 0)
  have he (u : Site) (hu : u ∈ box 1) :
      |∑ z ∈ edge r u, f (y + z)| ≤ 6 * (2 * (r : ℝ) + 1) ^ 2 * B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun z _ => hf (y + z)).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (edge_card hu r) hB
  rw [crop r hv, crop r hw, ← mul_sub, add_sub_add_right_eq_sub, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (card_pos r).le)]
  refine (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
    (add_le_add (he v hv) (he w hw))) (inv_nonneg.mpr (card_pos r).le)).trans_eq ?_
  rw [box_card]
  push_cast
  have hr : 0 < 2 * (r : ℝ) + 1 := by positivity
  field_simp
  ring

theorem blur_derivative (r : ℕ) (hf : ∀ x, |f x| ≤ B) (i : Fin 3) (y : Site) :
    |delta i (blur r f) y| ≤ 12 / (2 * (r : ℝ) + 1) * B :=
  blur_step r (step_mem i) (negative_mem i) hf y

theorem blur_third (r : ℕ) (hf : ∀ x, |f x| ≤ B) (i k : Fin 3)
    (hu : v ∈ box 1) (y : Site) :
    let d := delta k (delta i (blur r (blur r (blur r f))))
    |d (y + v) - d y| ≤ (12 / (2 * (r : ℝ) + 1)) ^ 3 * B := by
  dsimp only
  have h₁ := blur_derivative r hf i
  have h₂ := blur_derivative r h₁ k
  have h₃ := blur_step r hu (origin_mem 1) h₂ y
  rw [add_zero] at h₃
  rw [blur_delta r (blur r (blur r f)) i, blur_delta r (blur r f) i,
    blur_delta r (blur r (delta i (blur r f))) k]
  exact h₃.trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local
end
