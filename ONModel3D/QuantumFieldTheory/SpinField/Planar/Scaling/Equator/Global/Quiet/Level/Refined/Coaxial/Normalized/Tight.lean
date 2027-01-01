module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Normalized.Statement
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Radial Lipschitz estimates at the scale of a fixed point. -/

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

theorem enlarge (hf : Tight A f) (he : A ≤ B) : Tight B f :=
  ⟨fun r hr => (hf.1 r hr).trans he,fun r hr s hs =>
    (hf.2 r hr s hs).trans (mul_le_mul_of_nonneg_right he (abs_nonneg _))⟩

theorem fixed (h : |c| ≤ A) : Tight A (fun _ => c) :=
  ⟨fun _ _ => h,fun _ _ _ _ => by
    rw [dist_self]
    exact mul_nonneg ((abs_nonneg _).trans h) (abs_nonneg _)⟩

theorem diff (hf : Tight A f) (hr : r ∈ widths) (hs : s ∈ widths) :
    |f r - f s| ≤ A*|r-s| := (Real.dist_eq _ _).symm.trans_le (hf.2 r hr s hs)

theorem plus (hf : Tight A f) (hg : Tight B f') :
    Tight (A+B) (fun r => f r + f' r) := by
  refine ⟨fun r hr => (abs_add_le ..).trans (add_le_add (hf.1 r hr) (hg.1 r hr)),?_⟩
  intro r hr s hs
  rw [add_mul]
  exact (dist_add_add_le ..).trans (add_le_add (hf.2 r hr s hs) (hg.2 r hr s hs))

theorem minus (hf : Tight A f) : Tight A (fun r => -f r) := by
  refine ⟨fun r hr => by rw [abs_neg]; exact hf.1 r hr,?_⟩
  intro r hr s hs
  rw [dist_neg_neg]
  exact hf.2 r hr s hs

theorem times (hf : Tight A f) (hg : Tight B f') :
    Tight (2*A*B) (fun r => f r * f' r) := by
  constructor
  · intro r hr
    have ha := (abs_nonneg _).trans (hf.1 r hr)
    have hb := (abs_nonneg _).trans (hg.1 r hr)
    rw [abs_mul]
    exact (mul_le_mul (hf.1 r hr) (hg.1 r hr) (abs_nonneg _) ha).trans
      (by linarith only [mul_nonneg ha hb])
  intro r hr s hs
  have ha := (abs_nonneg _).trans (hf.1 r hr)
  rw [Real.dist_eq,show f r*f' r - f s*f' s =
    f r*(f' r-f' s)+(f r-f s)*f' s by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul (hf.1 r hr) (diff hg hr hs) (abs_nonneg _) ha)
    (mul_le_mul (diff hf hr hs) (hg.1 s hs) (abs_nonneg _) (by positivity))).trans_eq (by ring)

theorem scale (hf : Tight A f) (c : ℝ) : Tight (|c| * A) (fun r => c * f r) := by
  refine ⟨fun r hr => ?_,?_⟩
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hf.1 r hr) (abs_nonneg _)
  intro r hr s hs
  rw [Real.dist_eq,← mul_sub,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (diff hf hr hs) (abs_nonneg _)

end Normalized
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial
end
