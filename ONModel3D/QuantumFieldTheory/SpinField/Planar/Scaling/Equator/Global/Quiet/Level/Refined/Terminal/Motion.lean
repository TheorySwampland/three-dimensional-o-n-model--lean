module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Latitude.Height

/-! Uniform geometric input for the single-cap replacement estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal

open Set Metric
open Loop.Ratio (radius)
open Latitude (belt widths)
open scoped Pointwise

def view (θ r : ℝ) (E : Set ℂ) := Level.orbit (θ,r) • E

structure Rim (n : ℕ) (C h : ℝ) (E : Set ℂ) : Prop where
  opened : IsOpen E
  circles : ∃ K : Finset (ℂ × ℝ), K.card ≤ n ∧
    frontier E ⊆ ⋃ i ∈ K, sphere i.1 i.2 ∧
    (∀ i ∈ K, ‖i.1‖ ≤ C ∧ h^3 ≤ i.2 ∧ i.2 ≤ 3 ∧ (i.2 ≤ C*h ∨ 1 ≤ C*i.2)) ∧
    ∀ i ∈ K, ∀ j ∈ K, i ≠ j → h^3 ≤ dist i j

/-- A nested replacement inside one moving cap. Strictly more than
the indicated radial increment separates any two stages. -/
structure Motion (n : ℕ) (C θ h : ℝ) (F E : ℝ → Set ℂ) : Prop where
  shape : ∀ r ∈ widths, Rim n C h (F r) ∧ Rim n C h (E r)
  inside : ∀ r ∈ widths, F r ⊆ E r ∧ E r ⊆ Physical.hull (radius (θ,r))
  later : ∀ r ∈ widths, ∀ s ∈ widths, r + C*h^2 < s →
    view θ r (E r) ⊆ view θ s (F s)
  tip : ∃ p : ℝ → ℂ, (∀ r ∈ widths, ∀ s ∈ widths, dist (p r) (p s) ≤ C*|r-s|) ∧
    ∀ r ∈ widths, view θ r (E r) \ view θ r (F r) ⊆ closedBall (p r) (C*h)

variable {n : ℕ} {C h : ℝ} {U : Set ℂ}

theorem Rim.covers (he : Rim n C h U) (hh : 0 < h) :
    Transverse.Circles (frontier U) := by
  obtain ⟨K,_,hk,hv,_⟩ := he.circles
  exact ⟨K,fun i hi => (pow_pos hh 3).trans_le (hv i hi).2.1,hk⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal
end
