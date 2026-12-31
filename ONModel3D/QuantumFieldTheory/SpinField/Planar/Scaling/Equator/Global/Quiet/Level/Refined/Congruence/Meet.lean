module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Definition

/-! Compare intersections on either half of a short great-circle triple with
the standard pair centred symmetrically about the pole. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence

open Set Real Filter MeasureTheory
open Latitude (belt widths)
open Loop.Ratio (radius)

def Meet (F : ℝ × ℝ → Set ℂ → ℝ) (t : ℝ × ℝ → ℝ) : Prop :=
  ∀ {θ d d' φ ψ φ' ψ' : ℝ}, θ ∈ belt →
    d ∈ insert θ (Icc 0 (1/100)) → d' ∈ insert θ (Icc 0 (1/100)) →
    sin d * |sin ((φ-ψ)/2)| = sin d' * |sin ((φ'-ψ')/2)| →
    sin d * |sin ((φ-ψ)/2)| ≤ 1/100 →
    ∀ᵐ r : ℝ, r ∈ widths →
    Cap.Select.Aligned (radius (θ,r)) (t (θ,r)) (Bow.cap (θ,r) d φ ∩ Bow.cap (θ,r) d ψ) →
    Cap.Select.Aligned (radius (θ,r)) (t (θ,r)) (Bow.cap (θ,r) d' φ' ∩ Bow.cap (θ,r) d' ψ') →
    F (θ,r) (Bow.cap (θ,r) d φ ∩ Bow.cap (θ,r) d ψ) = F (θ,r) (Bow.cap (θ,r) d' φ' ∩ Bow.cap (θ,r) d' ψ')

def LegMeet (F : ℝ × ℝ → Set ℂ → ℝ) (t : ℝ × ℝ → ℝ) : Prop :=
  ∀ {θ p φ : ℝ}, θ ∈ belt → p ∈ Icc 0 (1/100) →
    ∀ᵐ r : ℝ, r ∈ widths →
      Cap.Select.Aligned (radius (θ,r)) (t (θ,r))
        (Bow.cap (θ,r) p φ ∩ Bow.cap (θ,r) 0 0) →
      Cap.Select.Aligned (radius (θ,r)) (t (θ,r)) (Bow.cap (θ,r) (p/2) π ∩ Bow.cap (θ,r) (p/2) 0) →
      F (θ,r) (Bow.cap (θ,r) p φ ∩ Bow.cap (θ,r) 0 0) =
        F (θ,r) (Bow.cap (θ,r) (p/2) π ∩ Bow.cap (θ,r) (p/2) 0)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence
