module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Normalized.Denominator
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The center shift contributes only the quadratic part of
the pointwise price, uniformly over the prescribed height. -/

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
variable {f f' : Space → ℝ → ℝ}

def numerator (θ α γ c h : ℝ) (Q : ℝ → Rigid) (k l : ℝ → ℝ)
    (f f' : Space → ℝ → ℝ) (x : Space) (r : ℝ) :=
  α*(k r*f x r) + γ*(l r*f' x r) + -(2*c*h*window θ Q x r)

def amount (E : ℝ) := 8*E + 18*(1+E)

theorem offset_bound (ha : 0 < a) (he : 0 < ε) (hb : 0 < b)
    (hc : Allowed b c) (hu : 0 ≤ h) (hh : h ≤ u) (hd : b*u ≤ ε*a^2) (x : Space) :
    |2*c*h| ≤ 2*ε*errorSize a x := by
  rw [mul_assoc,abs_mul,abs_of_pos two_pos,abs_mul,abs_of_nonneg hu,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul (allowed_bound hb hc) hh hu hb.le).trans
    (hd.trans (mul_le_mul_of_nonneg_left (size_lower ha x) he.le))) zero_le_two

theorem numerator_tight (hE : 1 ≤ E) (ht : θ ∈ belt)
    (hv : View E θ a ε g b₁ b₂ P Q t v m n) (ha : 0 < a) (he : 0 < ε)
    (hα : Blend b₁ b₂ c α γ) (hk : Tight E k) (hl : Tight E l)
    (hf : Tight (ε*errorSize a x) (f x)) (hf' : Tight (ε*errorSize a x) (f' x))
    (ho : |2*c*h| ≤ 2*ε*errorSize a x) (hx : ‖x‖ = 1) :
    Tight (amount E * ε * errorSize a x) (numerator θ α γ c h Q k l f f' x) := by
  have hp := zero_lt_one.trans_le hE
  have hs := (sq_nonneg a).trans (size_lower ha x)
  refine enlarge (plus (plus (scale (times hk hf) α) (scale (times hl hf') γ))
    (minus (scale (window_tight hE ht hv hx) (2*c*h)))) ?_
  have hm : 0 ≤ 2*E*(ε*errorSize a x) := by positivity
  unfold amount
  linarith only [mul_le_mul_of_nonneg_right hα.left hm,mul_le_mul_of_nonneg_right hα.right hm,
    mul_le_mul_of_nonneg_right ho (show 0 ≤ 9*(1+E) by positivity)]

end Normalized
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial
end
