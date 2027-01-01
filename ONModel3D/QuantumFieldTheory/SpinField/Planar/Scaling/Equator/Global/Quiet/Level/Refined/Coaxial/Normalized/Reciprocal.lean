module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Normalized.Tight
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Keep the lower bound visible in the reciprocal cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial
namespace Normalized

open Metric Real Set Biarc
open Bow.Fan (Chart Steady Sweep Wide radialSize)
open Latitude (widths belt)
open Stack.Portal (Tight pitch View Exact Rigid value residual Factor)
open scoped RealInnerProductSpace

variable {E θ a ε δ η r s b b₁ b₂ U u c h C β : ℝ} {x : Space}
    {g : Chart} {P : ℝ → ℂ} {Q : ℝ → Rigid} {t v m n k l : ℝ → ℝ}

variable {A B : ℝ} {f f' : ℝ → ℝ}

theorem reciprocal (hb : 0 < B) (hf : Tight A f)
    (hp : ∀ r ∈ widths, 1/B ≤ f r) :
    Tight (B + B^2*A) (fun r => (f r)⁻¹) := by
  have h (r : ℝ) (hr : r ∈ widths) := lt_of_lt_of_le (by positivity : 0 < 1/B) (hp r hr)
  have he (r : ℝ) (hr : r ∈ widths) : |(f r)⁻¹| ≤ B := by
    rw [abs_of_pos (inv_pos.mpr (h r hr)),inv_le_comm₀ (h r hr) hb,← one_div]
    exact hp r hr
  constructor
  · intro r hr
    have ha := (abs_nonneg _).trans (hf.1 r hr)
    exact (he r hr).trans (le_add_of_nonneg_right (by positivity))
  intro r hr s hs
  have ha := (abs_nonneg _).trans (hf.1 r hr)
  have hn := (h r hr).ne'
  have hm := (h s hs).ne'
  have hu : (f r)⁻¹ - (f s)⁻¹ = (f r)⁻¹*(f s)⁻¹*(f s-f r) := by
    field_simp
  rw [Real.dist_eq,hu,abs_mul,abs_mul,abs_sub_comm (f s)]
  refine (mul_le_mul (mul_le_mul (he r hr) (he s hs) (abs_nonneg _) hb.le)
    (diff hf hr hs) (abs_nonneg _) (by positivity)).trans ?_
  rw [← sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hb.le) (abs_nonneg _)

end Normalized
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial
end
