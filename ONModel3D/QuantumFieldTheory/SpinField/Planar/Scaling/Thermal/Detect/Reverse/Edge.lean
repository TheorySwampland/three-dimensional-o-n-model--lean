module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Reverse.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Face
import Mathlib.Tactic.Linarith

/-! Joining the six face estimate and the edge corrections, with constants
for all rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Reverse
open Critical NonGaussian Filter MeasureTheory Real
open scoped Topology

variable {β : ℝ}

/-- The event-sensitive price of completing the six cuts. -/
def EdgeBound (ζ C : ℝ) (J : ℕ) : Prop :=
  ∀ᶠ r : ℕ in atTop, ∀ (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)), Row β ν →
    ∀ f, Test r f →
    ∀ k : ℕ, r ≤ 2 * k → k ≤ r →
    ∀ g m : ℕ, 8 * g ≤ r → J ≤ m → J * m ≤ g →
      average β k f ≤ partialMean β ν k m f + edgeCost ζ C r g m * average β (k - g) f

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {c ζ C D : ℝ} {J K : ℕ}

theorem FaceBound.step (hf : FaceBound c C J) (he : EdgeBound ζ D K)
    (hC : 0 ≤ C) : Step ζ c (max C D) (max J K) := by
  filter_upwards [hf, he] with r h₁ h₂ β ν hν f h H hH hp k hk hkr g m hg hm hgm
  have ha := (Nat.mul_le_mul_right m (le_max_left J K)).trans hgm
  have hb := (Nat.mul_le_mul_right m (le_max_right J K)).trans hgm
  have hface := h₁ β ν hν f h H hH hp k hk hkr m ((le_max_left J K).trans hm) (by omega)
  have hedge := h₂ β ν hν f h k hk hkr g m hg ((le_max_right J K).trans hm) hb
  exact hedge.trans (add_le_add
    (hface.trans (faceCost_mono hC (le_max_left _ _) _ _ _ _))
    (mul_le_mul_of_nonneg_right (edgeCost_mono (le_max_right _ _) _ _ _ _)
      (average_nonneg h _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse
end
