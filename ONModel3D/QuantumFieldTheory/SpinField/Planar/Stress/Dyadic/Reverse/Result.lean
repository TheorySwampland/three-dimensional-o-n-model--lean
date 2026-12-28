module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Reverse.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Reverse.Release
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Entropy.Fold
import Mathlib.Tactic.Linarith

/-!
# Reverse comparison from local edge deletion

The main face interpolation is used at each one of the nested free
cubes. The only edge estimate needed is the cost of one short piece
relative to the next free cube.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse

open Critical NonGaussian Filter MeasureTheory Real
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {β C : ℝ} {J : ℕ}

/-- If the strip cost has power `β`, then the reverse comparison has
power `β / (8 * (1 + β))`. -/
theorem PieceBound.reverse (h : PieceBound ν β C J) (hν : IsFreeBoundaryState betaChi ν)
    (ht : Current.BoundedTwist) (hβ : 0 < β) (hC : 0 < C) :
    ∃ d A : ℝ, 0 < d ∧ 0 < A ∧ ReverseMoment ν (β / (8 * (1 + β))) d A := by
  obtain ⟨a, B, L, ha, hB, hf⟩ := Fold.faceBound hν ht
  exact (hf.step (h.edge hν hC) hB.le).reverse hν hβ ha (by positivity)

theorem PieceBound.exists_reverse (h : PieceBound ν β C J) (hν : IsFreeBoundaryState betaChi ν)
    (ht : Current.BoundedTwist) (hβ : 0 < β) (hC : 0 < C) :
    ∃ γ d A : ℝ, 0 < γ ∧ γ ≤ 1 ∧ 0 < d ∧ 0 < A ∧ ReverseMoment ν γ d A := by
  obtain ⟨d, A, hd, hA, he⟩ := h.reverse hν ht hβ hC
  refine ⟨β / (8 * (1 + β)), d, A, by positivity, ?_, hd, hA, he⟩
  rw [div_le_one (by positivity)]
  linarith only [hβ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse
end
