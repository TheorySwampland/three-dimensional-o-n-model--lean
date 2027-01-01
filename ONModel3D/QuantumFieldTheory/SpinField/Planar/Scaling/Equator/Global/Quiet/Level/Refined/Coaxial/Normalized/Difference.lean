module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Normalized.Center
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Small support errors force the two scale factors to agree
up to a uniform multiple of the requested tolerance. -/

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

theorem comparison {A B d y f f' : ℝ} (hE : 1 ≤ E) (_he : 0 < ε)
    (hd : 1/1000 ≤ |d|) (ha : |A| ≤ E) (hb : |B| ≤ E)
    (hf : |f| ≤ ε*4) (hf' : |f'| ≤ ε*4)
    (h₁ : A*(y+f) = d) (h₂ : B*(y+f') = d) :
    |A-B| ≤ 8000*E^2*ε := by
  have hid : (A-B)*d = A*B*(f'-f) := by
    linear_combination B * h₁ - A * h₂
  have hbound := mul_le_mul_of_nonneg_left hd (abs_nonneg (A-B))
  rw [← abs_mul,hid,abs_mul,abs_mul] at hbound
  have hu := mul_le_mul (mul_le_mul ha hb (abs_nonneg _) (zero_le_one.trans hE))
    ((abs_sub _ _).trans (add_le_add hf' hf)) (abs_nonneg _) (mul_self_nonneg E)
  linarith only [hbound,hu]

theorem difference (hE : 1 ≤ E) (ht : θ ∈ belt) (hw : Wide θ g)
    (ha : a ∈ Ioc (0:ℝ) 1) (he : 0 < ε)
    {f f' : Space → ℝ → ℝ} (hf : ∀ x, Tight (ε*errorSize a x) (f x))
    (hf' : ∀ x, Tight (ε*errorSize a x) (f' x))
    (hk : Tight E k) (hl : Tight E l)
    (hk' : ∀ r ∈ widths, ∀ z : ℂ, let x := physical θ Q r z;
       k r * (pitch a (radialSize θ g r) * gap a x + f x r - x 2) =
         residual (orbit (θ,r)) g r b₁ z)
    (hl' : ∀ r ∈ widths, ∀ z : ℂ, let x := physical θ Q r z;
       l r * (pitch a (radialSize θ g r) * gap a x + f' x r - x 2) =
         residual (orbit (θ,r)) g r b₂ z)
    (hr : r ∈ widths) : |k r-l r| ≤ 8000*E^2*ε := by
  let x := physical θ Q r (g.center r)
  have hx := size_upper ha (physical_unit θ Q r (g.center r))
  refine comparison (y := pitch a (radialSize θ g r) * gap a x - x 2)
    hE he (center_bound (b := b₁) ht hw hr) (hk.1 r hr) (hl.1 r hr)
    (((hf x).1 r hr).trans (mul_le_mul_of_nonneg_left hx he.le))
    (((hf' x).1 r hr).trans (mul_le_mul_of_nonneg_left hx he.le)) ?_ ?_
  · rw [sub_add_eq_add_sub]
    exact hk' r hr _
  rw [sub_add_eq_add_sub,center_eq,← center_eq _ g r b₂]
  exact hl' r hr _

end Normalized
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial
end
