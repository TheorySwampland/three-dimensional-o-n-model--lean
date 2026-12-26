module

public import ONModel3D.StatisticalMechanics.Cylinder.Angular.Time

/-! Express the displacement penalty in units of the measured increment
coefficient. The cost of the cutoff gradients then vanishes with the width. -/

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

def adjusted (L : ℕ+) (ρ : ℝ) (R : ℕ) (δ : ℝ) := kappa L ρ R / (1-δ^2)

namespace Cover
variable (p : Cover N δ)

theorem margin (p : Cover N δ) (hδ : δ < 1) : 0 < 1-δ^2 := by
  nlinarith only [hδ,p.pos]

def rate (L : ℕ+) (ρ : ℝ) (R : ℕ) :=
  let q := shift (time L R) (step L)
  q ^ (-d N) * ((R:ℝ)/2 * (1/2 + p.loss) / L.val + ρ/(2*q*(1-δ^2)))

theorem rate_nonneg (hρ : 0 < ρ) (hδ : δ < 1) (hL : Even L.val)
    (hR : 0 < R) (hj : step L ≤ time L R) : 0 ≤ p.rate L ρ R := by
  have hp := p.margin hδ
  have hc := p.loss_nonneg
  have hq := shift_pos hj (half_time hL hR).1
  unfold rate
  dsimp only
  positivity

theorem rate_eq (ρ β : ℝ) (hδ : δ < 1) (hL : Even L.val)
    (hR : 0 < R) (hj : step L ≤ time L R) :
    p.rate L ρ R * ((L.val:ℝ)^2 / step L * gap N L β (step L)) =
    (time L R:ℝ)/step L * shift (time L R) (step L) ^ (-d N) *
      p.penalty (adjusted L ρ R δ) (shift (time L R) (step L)) * gap N L β (step L) := by
  have hq := shift_pos hj (half_time hL hR).1
  have h₀ := p.margin hδ
  have h₁ := Shape.width_pos L
  have h₂ : 0 < (step L:ℝ) := by exact_mod_cast step_pos L
  unfold rate penalty adjusted kappa
  dsimp only
  rw [(half_time hL hR).2]
  field_simp

theorem rate_limit (ρ : ℝ) (hδ : δ < 1) (hR : 0 < R) :
    Tendsto (fun L => p.rate L ρ R) widths
      (𝓝 ((2:ℝ)^(-d N) * (ρ/(2*2*(1-δ^2))))) := by
  have hs := shift_limit hR
  have h₀ := p.margin hδ
  have h₁ : Tendsto (fun L : ℕ+ => (R:ℝ)/2 * (1/2 + p.loss) / L.val) widths (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Chart.width_limit.mono_left Shape.widths_le)
  have h₂ := (tendsto_const_nhds (x := ρ)).div
    ((hs.const_mul 2).mul_const (1-δ^2)) (by positivity)
  simpa only [rate,zero_add,Pi.div_apply] using (hs.rpow_const (p := -d N) (Or.inl two_ne_zero)).mul (h₁.add h₂)

end Cover

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Angular
end
