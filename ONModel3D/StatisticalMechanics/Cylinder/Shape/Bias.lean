module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Center
import Mathlib.Tactic

/-! At the lower field the squared average length equals the spontaneous magnetization squared up to an error negligible on the total-field scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation
  (fieldLaw fieldFactor total)
open FixedCenter.Large (prismMap)

variable {N L : ℕ+} {β ρ m : ℝ} {r : ℕ} [NeZero r]
variable {a b : ℕ+ → ℝ}

theorem Estimate.bias (he : Estimate N β ρ m r a b) (hρ : 0 < ρ) (hm : 0 < m)
    (hs : Span a b) (hi : Anchor N β ρ m r a b) :
    Tendsto (fun L => (L.val : ℝ) * a L *
      ((∫ σ, ‖PhaseDiagram.torusMean σ‖^2 ∂ensemble N L β ρ m r (a L)) - m^2)) widths (𝓝 0) := by
  have hg := he.center_limit hs hi
  have h₁ := (hg.pow 2).div_atTop hs.large
  have h₂ := hg.const_mul (2 * drive ρ m r * m)
  have h₃ := he.low_limit hs
  have h₄ := (tendsto_const_nhds (x := d N ^ 2)).div_atTop hs.large
  have h := (((h₁.add h₂).add h₃).sub h₄).div_const (drive ρ m r ^ 2)
  rw [mul_zero, add_zero, add_zero, sub_zero, zero_div] at h
  refine h.congr' ?_
  filter_upwards [hs.positive] with L hL
  exact (center_identity (m := m) (drive_pos hρ hm r) (width_pos L) hL.1
    (radius_scaled N L β hρ hm r hL.1)).symm

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
