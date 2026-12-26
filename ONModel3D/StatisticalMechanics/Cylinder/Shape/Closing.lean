module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Anchor
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Assembly

/-! Combining the susceptibility input, high-field comparisons and the two radial endpoint bounds. -/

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
open Excess (upper lower)
variable {δ : ℝ}

theorem Data.window (h : Data N β ρ m δ r) (hδ : 0 < δ) (hd : δ < 1)
    (hr : SmallEndpoint N β ρ m r (lower δ)) (hu : SmallEndpoint N β ρ m 1 (lower δ)) :
    Window N β ρ m r (lower δ) (upper δ) := by
  have hs := Span.standard hδ hd
  exact ⟨hs.small,hs.large,hs.far,hr,hu,h.estimate,h.unit,h.high,h.twice⟩

theorem Relative.of_data (hρ : 0 < ρ) (hm : 0 < m)
    (h : ∀ r : ℕ, ∀ [NeZero r], ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ Data N β ρ m δ r ∧
      SmallEndpoint N β ρ m r (lower δ) ∧ SmallEndpoint N β ρ m 1 (lower δ)) :
    Relative N β ρ := by
  refine Relative.of_window hρ hm ?_
  intro r _
  obtain ⟨δ,hδ,hd,hi,hr,hu⟩ := h r
  exact ⟨_,_,hi.window hδ hd hr hu⟩

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
