module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Reverse.Piece
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Piece.Result

/-! The bound for one edge piece, with constants common to all rows. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Reverse
open NonGaussian Filter MeasureTheory

variable {β : ℝ}

theorem pieceBound (ht : Current.BoundedTwist) :
    ∃ ζ C : ℝ, 0 < ζ ∧ 0 < C ∧ ∃ J : ℕ, 1 ≤ J ∧ PieceBound ζ C J := by
  obtain ⟨ζ,C,hζ,hC,J,hJ,h⟩ := Piece.estimate ht
  refine ⟨ζ,C,hζ,hC,J,hJ,Eventually.of_forall ?_⟩
  intro r β ν hν f hf k hk hkr g m hg hm hgm D K hD hK hd hp
  have he := h β ν hν r f hf k hk hkr g m hg hm hgm D K hD hK hd hp
  exact sub_le_iff_le_add'.mp (abs_le.mp he).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse
end
