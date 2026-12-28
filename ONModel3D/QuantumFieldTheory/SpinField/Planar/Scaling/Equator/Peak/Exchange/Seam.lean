module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Exchange.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Exchange.Equation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Curvature.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Compare the terminal reading of one chart with the initial reading
of the next. Each has its own affine coefficients and its own cutoffs.
Only the common curvature interval requires a pointwise comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Exchange

open Curvature Real Set

def seamCost (w : Cutoff) (C : ℝ) : ℝ := 241 * π ^ 2 * w.bound.choose * C

variable {x y z C : ℝ} {f g : ℝ → ℝ}

theorem seamCost_nonneg (w : Cutoff) (hC : 0 ≤ C) : 0 ≤ seamCost w C := by
  have hp := zero_le_one.trans w.bound.choose_spec.1
  unfold seamCost
  positivity

theorem band_mono (h : z ≤ x) : band z ⊆ band x :=
  Icc_subset_Icc (exp_le_exp.mpr (neg_le_neg h)) (exp_le_exp.mpr h)

theorem seam (w : Cutoff) (hC : 0 ≤ C) (hz : 4 ≤ exp z) (hx : z ≤ x) (hy : z ≤ y)
    (hf : Controlled C x f) (hg : Controlled C y g)
    (hfc : ContinuousOn f (band x)) (hgc : ContinuousOn g (band y))
    (h : ∀ s ∈ band z, |f s - g s| ≤ C * exp (-(2 * z))) :
    |w.reading x f - w.reading y g| ≤ seamCost w C * exp (-(z / 4)) := by
  obtain ⟨hm, hw⟩ := w.bound.choose_spec
  have hl := restrict_reading w hm hw hz hx hf
  have hr := restrict_reading w hm hw hz hy hg
  have he := reading_bound w hm hw (mul_nonneg hC (exp_pos _).le)
    (f := fun s => f s - g s) h
  rw [reading_sub w (hfc.mono (band_mono hx)) (hgc.mono (band_mono hy)),
    ← mul_assoc w.bound.choose, ← mul_assoc (π ^ 2), mul_assoc _ (exp _), ← exp_add] at he
  have hz' := one_le_exp_iff.mp (by linarith only [hz] : 1 ≤ exp z)
  have he' := he.trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (by linarith only [hz'] : -(2 * z) + 3 / 2 * z ≤ -(z / 4)))
    (mul_nonneg (sq_nonneg _) (mul_nonneg (zero_le_one.trans hm) hC)))
  unfold seamCost
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp hl).1, (abs_le.mp he').1, (abs_le.mp hr).2],
    by linarith only [(abs_le.mp hl).2, (abs_le.mp he').2, (abs_le.mp hr).1]⟩

/-- On consecutive sites the physical depth can lose at most one,
including on the last step before the inner endpoint. -/
theorem next_scale {β : ℝ} (hβ : 0 < β) (L R : ℝ) (j : ℕ) :
    scale β L R j - 1 ≤ scale β L R (j + 1 : ℕ) := by
  have h₁ := min_le_left ((j : ℝ) ^ (β + β)) (min (j - L) (R - j))
  have h₂ := (min_le_right ((j : ℝ) ^ (β + β)) (min (j - L) (R - j))).trans (min_le_left _ _)
  have h₃ := (min_le_right ((j : ℝ) ^ (β + β)) (min (j - L) (R - j))).trans (min_le_right _ _)
  unfold scale
  refine le_min ((sub_le_self _ zero_le_one).trans (h₁.trans
    (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.le_succ j))
      (add_pos hβ hβ).le))) ?_
  rw [Nat.cast_add, Nat.cast_one]
  exact le_min (by linarith only [h₂]) (by linarith only [h₃])

/-- The comparison only uses half the depth of the earlier chart.
This fixed choice avoids relating the two cutoff derivatives. -/
theorem next_window {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) {L R : ℝ} {j : ℕ}
    (h : 2 ≤ scale β L R j) :
    γ * scale β L R j / 2 ≤ γ * scale β L R (j + 1 : ℕ) := by
  have ht : scale β L R j / 2 ≤ scale β L R (j + 1 : ℕ) := by
    linarith only [next_scale hβ L R j, h]
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ht hγ.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Exchange
