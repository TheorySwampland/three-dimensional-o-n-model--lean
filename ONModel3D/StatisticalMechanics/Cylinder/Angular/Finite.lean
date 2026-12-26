module

public import ONModel3D.StatisticalMechanics.Cylinder.Angular.Rate

/-! A finite-width lower bound for the angular test in terms of the
mean-square radius error and the short-time displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Angular

open MeasureTheory Filter
open Direction (layerMean)
open Cylinder.Frame (normal)
open Shape (widths d)
open scoped InnerProductSpace Topology

variable {N L : ℕ+} {β ρ μ : ℝ} {R j m : ℕ}

variable {δ : ℝ}

namespace Cover
variable (p : Cover N δ)

theorem finite (hβ : 0 ≤ β) (hρ : 0 < ρ) (μ : ℝ)
    (hδ : δ < 1) (hL : Even L.val) (hR : 0 < R) (hj : step L ≤ time L R) :
    bonus N * (μ^2 - error N L β μ) -
      p.rate L ρ R * ((L.val:ℝ)^2 / step L * gap N L β (step L)) -
      error N L β μ ≤ μ^2 * test N L β ρ R := by
  have hk : 0 ≤ kappa L ρ R := by unfold kappa; positivity
  have hA : 0 ≤ adjusted L ρ R δ := div_nonneg hk (p.margin hδ).le
  have he : kappa L ρ R = adjusted L ρ R δ * (1-δ^2) :=
    (div_mul_cancel₀ _ (p.margin hδ).ne').symm
  have hu := (p.comparison L hβ (step_pos L) hj hA).trans
    (p.upper L β μ hA he hk (half_time hL hR).1)
  have hs := mul_le_mul_of_nonneg_right (shift_bound N (step_pos L) hj)
    (show 0 ≤ square N L β from integral_nonneg fun _ => sq_nonneg _)
  have ht := mul_le_mul_of_nonneg_left (square_lower N L β μ) (bonus_pos N).le
  rw [p.rate_eq ρ β hδ hL hR hj]
  unfold test
  unfold signal at hu
  linarith only [hu,hs,ht]

end Cover

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Angular
end
