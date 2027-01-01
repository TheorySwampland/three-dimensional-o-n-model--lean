module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Normalized.Tight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Isolate the radial error in one supporting equation. The
size bound keeps the quadratic term at the two endpoints. -/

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

def correction (θ a j : ℝ) (g : Chart) (t m : ℝ → ℝ) (x : Space) (r : ℝ) :=
  gap a x * (t r - pitch a (radialSize θ g r)) + (x 1-j)*m r

theorem correction_eq (θ a j : ℝ) (g : Chart) (t m : ℝ → ℝ) (x : Space) (r : ℝ) :
    Stack.Portal.value a (t r) (m r) j x =
    pitch a (radialSize θ g r) * gap a x + correction θ a j g t m x r - x 2 := by
  unfold Stack.Portal.value correction gap
  ring

theorem size_lower (ha : 0 < a) (x : Space) : a^2 ≤ errorSize a x :=
  le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (mul_nonneg ha.le (abs_nonneg _)))

theorem size_upper (ha : a ∈ Ioc (0:ℝ) 1) (hx : ‖x‖ = 1) : errorSize a x ≤ 4 := by
  have hu := (component x 0).trans_eq hx
  have hv := (component x 1).trans_eq hx
  have hw : √(1-a^2) ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one,by linarith only [sq_nonneg a]⟩
  have hg : |gap a x| ≤ 2 := by
    rw [gap]
    exact (abs_sub ..).trans (by rw [abs_of_nonneg (sqrt_nonneg _)]; linarith only [hu,hw])
  rw [errorSize]
  have hh : a^2 ≤ 1 := pow_le_one₀ ha.1.le ha.2
  linarith only [hg,mul_le_mul ha.2 hv (abs_nonneg _) zero_le_one,hh]

theorem correction_tight {j : ℝ} (hj : |j| = a) (ha : a ∈ Ioc (0:ℝ) 1) (he : 0 < ε)
    (ht : Tight (ε*a) (fun r => t r - pitch a (radialSize θ g r)))
    (hm : Tight (ε*a) m) (x : Space) :
    Tight (ε*errorSize a x) (correction θ a j g t m x) := by
  refine enlarge (plus (scale ht (gap a x)) (scale hm (x 1-j))) ?_
  have hi : |x 1-j| ≤ |x 1| + a := (abs_sub ..).trans_eq (by rw [hj])
  rw [errorSize]
  linarith only [mul_le_mul_of_nonneg_right hi (mul_pos he ha.1).le,
    mul_le_mul_of_nonneg_left ha.2 (mul_nonneg (abs_nonneg (gap a x)) he.le)]

end Normalized
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial
end
