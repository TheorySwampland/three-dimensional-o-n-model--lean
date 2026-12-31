module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Source.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Ratio

/-! The ordinary common dilation law extends to the full word algebra. Radial powers agree with simultaneous changes of all leg units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark

open Speed.Depth.Radial.Magnetic.Word
open Critical (Spacing)
open Letter.Period.Magnetic.Short (lens)

variable {J : Type} [CommRing J]

theorem word_induction {P : Space J → Prop} (x : Space J)
    (h : ∀ w : Family, Plain w → P (word J w))
    (ha : ∀ y z, P y → P z → P (y+z)) (hs : ∀ (r : J) y, P y → P (r • y)) : P x := by
  induction x using AddMonoidAlgebra.induction_on with
  | of w =>
    have he := h (Source.list id w) (Source.list_plain _ _)
    rw [Source.list_word,Cut.Free.product,Multiset.map_id] at he
    exact he
  | add _ _ hy hz => exact ha _ _ hy hz
  | smul r y hy => exact hs r y hy

theorem radial_move (B : Spacing) (x : Space J) (n : ℕ) :
    (radial J B^n) x = move J (lens B n) x := by
  induction x using word_induction with
  | h w _ => rw [radial_word,move_word]
  | ha y z hy hz => rw [map_add,map_add,hy,hz]
  | hs r y hy => rw [map_smul,map_smul,hy]

variable {L : Space J →ₗ[J] J} {B : Spacing} {r : J}

theorem Dilates.move (h : Dilates (moment L) B r) (n : ℕ) (x : Space J) :
    L (Mark.move J (lens B n) x) = L x := by
  induction x using word_induction with
  | h w hw =>
    rw [move_word]
    exact h.common _ _ hw
  | ha y z hy hz => rw [map_add,map_add,map_add,hy,hz]
  | hs r y hy => rw [map_smul,map_smul,map_smul,hy]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark
end
