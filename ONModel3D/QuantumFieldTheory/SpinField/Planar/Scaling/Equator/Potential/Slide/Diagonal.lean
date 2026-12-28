module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Slide.Gap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A two-jump comparison for the signed diagonal term at a fixed time test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

namespace Slide

variable {F : ℝ → ℝ → ℝ → ℝ} {g : ℝ → ℝ → ℝ} {D : ℝ → ℝ}
  {t T b B : ℝ} {a : ℕ}

/-- The scaled diagonal force before subtraction of the disk term. -/
def diagonal (F : ℝ → ℝ → ℝ → ℝ) (b s : ℝ) := 2 * Real.exp s * F s b b

private theorem pointwise (h : ∀ s, Ordered (F s) B)
    (he : ∀ u ∈ Ioc 0 B, ∀ s, g u s = D s - 2 * Real.exp s * mean (F s) u)
    (hb : 0 < b) (hB : 4 * b ≤ B) (s : ℝ) :
    |diagonal F b s - D s + g b s| ≤ 2 * (g b s - g (4 * b) s) := by
  obtain ⟨h₁, h₂⟩ := (h s).fourfold hb hB
  have hp : 0 ≤ 2 * Real.exp s := mul_nonneg zero_le_two (Real.exp_pos s).le
  rw [diagonal, he b ⟨hb, by linarith only [hb, hB]⟩, he _ ⟨by positivity, hB⟩]
  have hn := mul_nonneg hp h₁
  rw [abs_of_nonneg (by linarith only [hn])]
  linarith only [mul_le_mul_of_nonneg_left h₂ hp]

/-- Integrate the equal-radius force against a time test. The two
disk terms cancel pointwise before any absolute value is estimated. -/
theorem integrated_diagonal (h : ∀ s, Ordered (F s) B)
    (he : ∀ u ∈ Ioc 0 B, ∀ s, g u s = D s - 2 * Real.exp s * mean (F s) u)
    (ho : ∀ s, AntitoneOn (fun v => g v s) (Ioc 0 B))
    (hi : ∀ v ∈ Ioc 0 B, IntegrableOn (fun s => g v (t + s)) (band a))
    (hb : 0 < b) (hB : 4 * b ≤ B) (hT : 0 < T) (ha : T ≤ a) (n : ℕ)
    (hd : IntervalIntegrable (fun s => diagonal F b (t + s) - D (t + s)) volume 0 T) :
    |tested (fun s => diagonal F b (t + s) - D (t + s)) T n +
      tested (fun s => g b (t + s)) T n| ≤ 2 * cost g a b t := by
  have h₁ : b ∈ Ioc 0 B := ⟨hb, by linarith only [hb, hB]⟩
  have h₂ : 2 * b ∈ Ioc 0 B := ⟨by positivity, by linarith only [hb, hB]⟩
  have h₄ : 4 * b ∈ Ioc 0 B := ⟨by positivity, hB⟩
  have hzero : (0 : ℝ) ∈ band a := ⟨neg_nonpos.mpr (Nat.cast_nonneg _), Nat.cast_nonneg _⟩
  have hmem : T ∈ band a := ⟨hzero.1.trans hT.le, ha⟩
  have hf (v : ℝ) (hv : v ∈ Ioc 0 B) :
      IntervalIntegrable (fun s => g v (t + s)) volume 0 T :=
    intervalIntegrable_iff.mpr ((hi v hv).mono_set (uIoc_subset_uIcc.trans
      (uIcc_subset_Icc hzero hmem)))
  have hc := (cutoff_smooth T n).continuous.continuousOn
    (s := uIcc (0 : ℝ) T)
  have hdif : IntervalIntegrable (fun s => 2 * (g b (t + s) - g (4 * b) (t + s))) volume 0 T :=
    ((hf _ h₁).sub (hf _ h₄)).const_mul _
  unfold tested
  rw [← intervalIntegral.integral_add (hd.continuousOn_mul hc)
    ((hf _ h₁).continuousOn_mul hc), ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le hT.le ?_ hdif).trans ?_
  · refine .of_forall fun s _ => ?_
    rw [← mul_add, Real.norm_eq_abs, abs_mul, abs_of_nonneg (cutoff_range T n s).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (cutoff_range T n s).2).trans
      (pointwise h he hb hB _)
  · have hlow := (le_abs_self _).trans (change_le ho hi hzero hmem hb h₂.2)
    have hhigh := (le_abs_self _).trans (change_le ho hi hzero hmem h₂.1
      (show 2 * (2 * b) ≤ B by linarith only [hB]))
    rw [change, intervalIntegral.integral_sub (hf _ h₁) (hf _ h₂)] at hlow
    rw [change, show 2 * (2 * b) = 4 * b by ring,
      intervalIntegral.integral_sub (hf _ h₂) (hf _ h₄)] at hhigh
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (hf _ h₁) (hf _ h₄)]
    unfold cost
    linarith only [hlow, hhigh, jump_nonneg g a (4 * b) t]

end Slide

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
