module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Average
public import UniqueCFT.Selection.Loop.Shift
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Smoothing a one-sided bound with a dependence on the shifted radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

open Filter MeasureTheory Set Real
open UniqueCFT.Selection UniqueCFT.Selection.Loop
open scoped Topology

variable {U : Ultrafilter ℕ} {α v C : ℝ}

private theorem interpolate (ha : 0 < α) (hv : 0 < v) (hc : 0 ≤ C)
    {s f : ℝ} (h₀ : f ≤ C) (h₁ : f ≤ C * exp (α*|s|) * v ^ (1/8:ℝ)) :
    timeKernel α s * f ≤ timeKernel (α/2) s * (2*C*v ^ (1/16:ℝ)) := by
  let w := exp (α/2*|s|) * v ^ (1/16:ℝ)
  have hw : 0 ≤ w := by unfold w; positivity
  have hw₂ : C * exp (α*|s|) * v ^ (1/8:ℝ) = C*(w*w) := by
    unfold w
    rw [mul_mul_mul_comm (exp _) _ (exp _) _, ← exp_add, ← rpow_add hv,
      show α/2*|s| + α/2*|s| = α*|s| by ring,
      show (1/16:ℝ) + 1/16 = 1/8 by norm_num, mul_assoc]
  have h : f ≤ C*w := by
    rcases le_total w 1 with h|h
    · rw [hw₂] at h₁
      exact h₁.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hw h) hc)
    exact h₀.trans (le_mul_of_one_le_right hc h)
  refine (mul_le_mul_of_nonneg_left h (timeKernel_nonneg ha s)).trans_eq ?_
  unfold w timeKernel
  rw [show -(α/2)*|s| = -α*|s| + α/2*|s| by ring, exp_add]
  ring

/-- A strip bound and the moving-radius estimate give one averaged bound.
The same ultrafilter is retained throughout the comparison. -/
theorem transfer (ha : 0 < α) (hv : 0 < v) (hc : 0 ≤ C) {X F : ℝ → ℝ}
    {t : ℕ → ℝ} (hx : ∀ u, Weighted α X u) (hf : ∀ u, Weighted α F u)
    (hu : ∀ s, X s - F s ≤ C)
    (hm : ∀ᵐ s, ∀ x : ℕ → ℝ, Tendsto x U (𝓝 s) → ∀ᶠ i in U,
      X (t i + x i) - F (t i + x i) ≤ C * exp (α*|x i|) * v ^ (1/8:ℝ)) :
    ∀ᶠ i in U, smooth α X (t i) - smooth α F (t i) ≤
      (2*C+1) * v ^ (1/16:ℝ) := by
  let f (i : ℕ) (s : ℝ) := timeKernel α s * X (t i+s) - timeKernel α s * F (t i+s)
  have hi : ∀ i, Integrable (f i) := fun i => (hx (t i)).sub (hf (t i))
  have hg := (kernel_integrable (half_pos ha)).mul_const (2*C*v ^ (1/16:ℝ))
  have hb := (kernel_integrable ha).mul_const C
  have he := rpow_pos_of_pos hv (1/16:ℝ)
  have hw := average (U := U) hi hg hb
    (fun s => mul_nonneg (timeKernel_nonneg (half_pos ha) s) (by positivity))
    (fun s => mul_nonneg (timeKernel_nonneg ha s) hc) (by
      intro i s
      unfold f
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (hu _) (timeKernel_nonneg ha s)) (by
      filter_upwards [hm] with s hs
      intro x ht
      filter_upwards [hs x ht] with i h
      unfold f
      rw [← mul_sub]
      exact interpolate ha hv hc (hu _) h) he
  filter_upwards [hw] with i h
  unfold f at h
  rw [integral_sub (hx _) (hf _), integral_mul_const, kernel_mass (half_pos ha), one_mul] at h
  rw [add_mul,one_mul]
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
