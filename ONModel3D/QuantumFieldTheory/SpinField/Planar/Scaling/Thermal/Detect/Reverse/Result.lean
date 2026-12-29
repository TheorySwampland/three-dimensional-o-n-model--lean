module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Reverse.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Release
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Fold
import Mathlib.Tactic.Linarith

/-! The estimate for one edge piece gives the reverse comparison for all
rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Reverse
open Critical NonGaussian Filter MeasureTheory Real
open scoped Topology

variable {β : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ζ C : ℝ} {J : ℕ}

/-- If the strip cost has power `ζ`, then the reverse comparison has
power `ζ / (8 * (1 + ζ))`. -/
theorem PieceBound.reverse (h : PieceBound ζ C J)
    (ht : Current.BoundedTwist) (hζ : 0 < ζ) (hC : 0 < C) :
    ∃ d A : ℝ, 0 < d ∧ 0 < A ∧ ReverseMoment (ζ / (8 * (1 + ζ))) d A := by
  obtain ⟨a, B, L, ha, hB, hf⟩ := Fold.faceBound ht
  exact (hf.step (h.edge hC) hB.le).reverse hζ ha (by positivity)

theorem PieceBound.exists_reverse (h : PieceBound ζ C J)
    (ht : Current.BoundedTwist) (hζ : 0 < ζ) (hC : 0 < C) :
    ∃ γ d A : ℝ, 0 < γ ∧ γ ≤ 1 ∧ 0 < d ∧ 0 < A ∧ ReverseMoment γ d A := by
  obtain ⟨d, A, hd, hA, he⟩ := h.reverse ht hζ hC
  refine ⟨ζ / (8 * (1 + ζ)), d, A, by positivity, ?_, hd, hA, he⟩
  rw [div_le_one (by positivity)]
  linarith only [hζ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse
end
