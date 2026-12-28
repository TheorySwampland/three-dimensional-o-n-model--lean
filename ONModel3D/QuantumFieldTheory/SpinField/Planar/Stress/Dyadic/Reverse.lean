module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Reverse.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Reverse.Piece

/-!
# Reverse comparison on the free lattice cube

Bounded twist implies a uniform stretched-exponential bound on the
free-box probability of events rare in the full state. The estimate
holds for every Borel test taking values in the unit interval.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open NonGaussian MeasureTheory

theorem reverseMoment_of_twist {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ γ c C : ℝ, 0 < γ ∧ γ ≤ 1 ∧ 0 < c ∧ 0 < C ∧ ReverseMoment ν γ c C := by
  obtain ⟨β, C, hβ, hC, J, _, h⟩ := Reverse.pieceBound hν ht
  exact h.exists_reverse hν ht hβ hC

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
