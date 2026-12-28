module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Reverse.Face
import Mathlib.Tactic.Linarith

/-!
# Joining the six face estimate and the edge corrections
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse

open Critical NonGaussian Filter MeasureTheory Real
open scoped Topology

/-- The event-sensitive price of completing the six cuts. -/
def EdgeBound (ν : ProbabilityMeasure (SpinConfiguration 2)) (β C : ℝ) (J : ℕ) : Prop :=
  ∀ᶠ r : ℕ in atTop, ∀ f, Test r f →
    ∀ k : ℕ, r ≤ 2 * k → k ≤ r →
    ∀ g m : ℕ, 8 * g ≤ r → J ≤ m → J * m ≤ g →
      average k f ≤ partialMean ν k m f + edgeCost β C r g m * average (k - g) f

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {c β C D : ℝ} {J K : ℕ}

theorem faceCost_mono (hC : 0 ≤ C) (hD : C ≤ D) (c : ℝ) (r m : ℕ) (H : ℝ) :
    faceCost c C r m H ≤ faceCost c D r m H := by
  unfold faceCost
  exact mul_le_mul hD (Real.exp_le_exp.mpr
    (sub_le_sub_right (mul_le_mul_of_nonneg_right hD (sq_nonneg _)) _))
    (exp_pos _).le (hC.trans hD)

theorem edgeCost_mono (hD : C ≤ D) (β : ℝ) (r g m : ℕ) :
    edgeCost β C r g m ≤ edgeCost β D r g m :=
  mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hD (by positivity)) (by positivity)

theorem FaceBound.step (hf : FaceBound ν c C J) (he : EdgeBound ν β D K)
    (hC : 0 ≤ C) : Step ν β c (max C D) (max J K) := by
  filter_upwards [hf, he] with r h₁ h₂ f h H hH hν k hk hkr g m hg hm hgm
  have ha := (Nat.mul_le_mul_right m (le_max_left J K)).trans hgm
  have hb := (Nat.mul_le_mul_right m (le_max_right J K)).trans hgm
  have hface := h₁ f h H hH hν k hk hkr m ((le_max_left J K).trans hm) (by omega)
  have hedge := h₂ f h k hk hkr g m hg ((le_max_right J K).trans hm) hb
  exact hedge.trans (add_le_add
    (hface.trans (faceCost_mono hC (le_max_left _ _) _ _ _ _))
    (mul_le_mul_of_nonneg_right (edgeCost_mono (le_max_right _ _) _ _ _ _)
      (h.average_nonneg _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse
end
