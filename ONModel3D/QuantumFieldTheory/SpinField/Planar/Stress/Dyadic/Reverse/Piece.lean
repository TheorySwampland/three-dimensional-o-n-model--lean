module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Reverse.Piece.Result

/-! One additional short strip, with error weighted by the free average
in the smaller cube. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse

open NonGaussian Filter MeasureTheory

theorem pieceBound {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ β C : ℝ, 0 < β ∧ 0 < C ∧ ∃ J : ℕ, 1 ≤ J ∧ PieceBound ν β C J := by
  obtain ⟨β,C,hβ,hC,J,hJ,h⟩ := Piece.estimate hν ht
  refine ⟨β,C,hβ,hC,J,hJ,Eventually.of_forall ?_⟩
  intro r f hf k hk hkr g m hg hm hgm D K hD hK hd hp
  have he := h r f hf k hk hkr g m hg hm hgm D K hD hK hd hp
  exact sub_le_iff_le_add'.mp (abs_le.mp he).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reverse
end
