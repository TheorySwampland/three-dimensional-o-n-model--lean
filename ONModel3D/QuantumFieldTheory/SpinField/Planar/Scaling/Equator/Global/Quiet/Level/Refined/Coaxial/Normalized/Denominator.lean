module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Normalized.Affine
import Mathlib.Tactic.LinearCombination
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Normalized.Difference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Normalized.Reciprocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The lower bound survives affine extrapolation because
the factors differ by much less than either one. -/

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

variable {α γ : ℝ}

def denom (α γ : ℝ) (k l : ℝ → ℝ) (r : ℝ) := α*k r + γ*l r

theorem denom_tight (hE : 1 ≤ E) (hb : Blend b₁ b₂ c α γ) (hk : Tight E k)
    (hl : Tight E l) : Tight (4*E) (denom α γ k l) := by
  have he := zero_le_one.trans hE
  exact enlarge (plus (scale hk α) (scale hl γ))
    (by linarith only [mul_le_mul_of_nonneg_right hb.left he,mul_le_mul_of_nonneg_right hb.right he])

theorem denom_lower (hE : 1 ≤ E) (hb : Blend b₁ b₂ c α γ)
    (hε : 16000*E^2*ε ≤ 1/(2*E)) (hl : 1/E ≤ l r)
    (hd : |k r-l r| ≤ 8000*E^2*ε) :
    1/(2*E) ≤ denom α γ k l r := by
  have hw : |α*(k r-l r)| ≤ 1/(2*E) := by
    rw [abs_mul]
    exact (mul_le_mul hb.left hd (abs_nonneg _) zero_le_two).trans (by linarith only [hε])
  have he : denom α γ k l r = l r + α*(k r-l r) := by
    unfold denom
    linear_combination l r * hb.add
  have ha : 1/E = 2*(1/(2*E)) := by
    have := zero_lt_one.trans_le hE
    field_simp
  rw [he]
  linarith only [hl,ha,(abs_le.mp hw).1]

theorem denom_range (hE : 1 ≤ E) (h : Tight (4*E) k) (hr : r ∈ widths)
    (hl : 1/(2*E) ≤ k r) : k r ∈ Icc (1/(10*E)) (10*E) := by
  have he := zero_lt_one.trans_le hE
  exact ⟨le_trans (one_div_le_one_div_of_le (by positivity) (by linarith only [he])) hl,
    by linarith only [(abs_le.mp (h.1 r hr)).2,he]⟩

end Normalized
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial
end
