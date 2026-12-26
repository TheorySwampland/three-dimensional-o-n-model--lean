module

public import ONModel3D.StatisticalMechanics.Cylinder.Angular.Packet

/-! The radial extension pays the spherical chord via the actual squared
layer displacement. This estimate also holds when one of the means vanishes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Angular

open MeasureTheory Filter
open Direction (layerMean)
open Cylinder.Frame (normal)
open Shape (widths d)
open scoped InnerProductSpace Topology

variable {N L : ℕ+} {β ρ μ : ℝ} {R j m : ℕ}

variable {δ κ A q : ℝ}

theorem radial_identity (s t : Layer N L) :
    ‖layerMean s-layerMean t‖^2 =
      (‖layerMean s‖-‖layerMean t‖)^2 +
      ‖layerMean s‖ * ‖layerMean t‖ * dist (normal s) (normal t)^2 := by
  rw [norm_sub_sq_real,chord]
  have hi : ⟪layerMean s, layerMean t⟫_ℝ =
      ‖layerMean s‖ * ‖layerMean t‖ * ⟪(normal s).val,(normal t).val⟫_ℝ := by
    calc
      _ = ⟪‖layerMean s‖ • (normal s).val, ‖layerMean t‖ • (normal t).val⟫_ℝ := by
        rw [Frame.recover_mean,Frame.recover_mean]
      _ = _ := by rw [real_inner_smul_left, real_inner_smul_right,mul_assoc]
  rw [hi]
  ring

namespace Cover

variable (p : Cover N δ)

def entry (A q : ℝ) (z : Layer N L × Layer N L) :=
  ‖layerMean z.1‖ * ‖layerMean z.2‖ * p.total A q (normal z.1) (normal z.2)

def penalty (A q : ℝ) := 1/2 + p.loss + A/(2*q)

theorem entry_bound (hA : 0 ≤ A) (hq : 0 < q) (z : Layer N L × Layer N L) :
    (‖layerMean z.1‖^2 + ‖layerMean z.2‖^2)/2 - p.entry A q z ≤
      p.penalty A q * ‖layerMean z.1-layerMean z.2‖^2 := by
  have h := mul_le_mul_of_nonneg_left (p.total_ge hA hq (normal z.1) (normal z.2))
    (show 0 ≤ ‖layerMean z.1‖ * ‖layerMean z.2‖ by positivity)
  have hn := p.loss_nonneg
  have h₁ : 0 ≤ (p.loss + A/(2*q))*(‖layerMean z.1‖ - ‖layerMean z.2‖)^2 := by positivity
  have h₂ : 0 ≤ ‖layerMean z.1‖ * ‖layerMean z.2‖ * dist (normal z.1) (normal z.2)^2 :=
    by positivity
  rw [radial_identity,entry,penalty]
  linarith only [h,h₁,h₂]

theorem entry_le (hA : 0 ≤ A) (hκ : κ = A * (1-δ^2)) (z : Layer N L × Layer N L) :
    p.entry A 1 z ≤ ‖layerMean z.1‖ * ‖layerMean z.2‖ *
      Real.exp (κ*(⟪(normal z.1).val,(normal z.2).val⟫_ℝ-1)) :=
  mul_le_mul_of_nonneg_left (p.total_le hA hκ _ _) (by positivity)

end Cover

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Angular
end
