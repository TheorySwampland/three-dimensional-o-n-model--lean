module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Normalized.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Normalized.Error
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At the common center the two residuals are equal and
bounded away from zero uniformly in both displacements. -/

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

theorem center_eq (o : ℝ) (g : Chart) (r b : ℝ) :
    residual o g r b (g.center r) = -(2*o^2/(4+‖o • g.center r‖^2) * g.radius r^2) := by
  simp only [Stack.Portal.residual,sub_self,norm_zero,inner_zero_right]
  ring

theorem center_bound (ht : θ ∈ belt) (hw : Wide θ g) (hr : r ∈ widths) :
    1/1000 ≤ |residual (orbit (θ,r)) g r b (g.center r)| := by
  let o := orbit (θ,r)
  have ho : 2 ≤ o := (show (2:ℝ) ≤ 21/10 by norm_num).trans (Pencil.orbit_range ht hr).1
  have hu : o ≤ 3 := (Pencil.orbit_range ht hr).2.trans (by norm_num)
  have hp : 0 ≤ o := zero_le_two.trans ho
  have hz : ‖o • g.center r‖ ≤ 3 := by
    rw [norm_smul,Real.norm_of_nonneg hp]
    exact (mul_le_mul hu ((hw.small r hr).trans (by norm_num : (1:ℝ)/100 ≤ 1))
      (norm_nonneg _) (by norm_num)).trans_eq (mul_one _)
  have h₁ : 1/2 ≤ 2*o^2/(4+‖o • g.center r‖^2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) hz 2,pow_le_pow_left₀ zero_le_two ho 2]
  rw [center_eq,abs_neg]
  refine le_trans ?_ (le_abs_self _)
  have hr' : 1/20 ≤ g.radius r := (show (1:ℝ)/20 ≤ 2/25 by norm_num).trans (hw.size r hr).1
  exact (show (1:ℝ)/1000 ≤ 1/2*(1/20)^2 by norm_num).trans
    (mul_le_mul h₁ (pow_le_pow_left₀ (by norm_num) hr' 2) (sq_nonneg _)
      (le_trans (by norm_num) h₁))

theorem physical_unit (θ : ℝ) (Q : ℝ → Rigid) (r : ℝ) (z : ℂ) :
    ‖physical θ Q r z‖ = 1 := by
  rw [physical,LinearIsometryEquiv.norm_map,Stack.Portal.lift,stereo_unit]

end Normalized
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial
end
