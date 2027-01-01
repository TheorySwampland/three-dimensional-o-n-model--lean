module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Normalized.Representation
import Mathlib.Tactic.Ring

/-! The corrected expression uses the actual stereographic
weight, even off the supporting circles. -/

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

theorem residual_sum (w : Blend b₁ b₂ c α γ) (o : ℝ) (g : Chart) (r : ℝ) (z : ℂ) :
    α*Stack.Portal.residual o g r b₁ z + γ*Stack.Portal.residual o g r b₂ z =
      Stack.Portal.residual o g r c z := by
  unfold Stack.Portal.residual
  let T := 2*o^2/(4+‖o • z‖^2)
  let Y := ‖z-g.center r‖^2 - g.radius r^2
  let L : ℝ := ⟪Stack.normal g r,z-g.center r⟫
  change α*(T*(Y-2*b₁*L)) + γ*(T*(Y-2*b₂*L)) = T*(Y-2*c*L)
  calc
    _ = T*((α+γ)*Y-2*(α*b₁+γ*b₂)*L) := by ring
    _ = _ := by rw [w.add,w.point,one_mul]

theorem rearrange {A B u v y d : ℝ} (hn : α*A+γ*B ≠ 0) :
    (α*A+γ*B) * (y+(α*A+γ*B)⁻¹ * (α*(A*u)+γ*(B*v)+ -d)) =
      α*(A*(y+u))+γ*(B*(y+v))-d := by
  rw [mul_add,mul_inv_cancel_left₀ hn]
  ring

theorem combine (p : Represents E θ a ε b₁ g Q k f)
    (p' : Represents E θ a ε b₂ g Q l f') (w : Blend b₁ b₂ c α γ)
    (hr : r ∈ widths) (hd : denom α γ k l r ≠ 0) (h : ℝ) (z : ℂ) :
    let x := physical θ Q r z
    let o := orbit (θ,r)
    denom α γ k l r * (pitch a (radialSize θ g r) * gap a x +
      (denom α γ k l r)⁻¹*numerator θ α γ c h Q k l f f' x r - x 2) =
      Stack.Portal.residual o g r c z - 2*c*h*(2*o^2/(4+‖o • z‖^2)) := by
  dsimp only
  rw [← sub_add_eq_add_sub,numerator,denom,window_eq,rearrange hd,
    sub_add_eq_add_sub,sub_add_eq_add_sub,p.exact_eq r hr,p'.exact_eq r hr,residual_sum w]

end Normalized
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial
end
