module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Sign
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Evaluation

/-! A free leg may denote an arbitrary open state. Substitution into the word algebra commutes with closure and each erasure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Source

open Finset
open Speed.Depth.Radial.Magnetic.Word.Cut (Program Wall)
open Speed.Depth.Radial.Magnetic.Word
open scoped Classical

variable {α β ι κ J : Type} [CommRing J] [Algebra ℝ J]
    (L : Space J →ₗ[J] J) (a : α → Space J) (g : β → J)

def pull : Cut.Free.Space J α →ₗ[J] J :=
  L.comp (substitute a).toLinearMap

def slot : Cut.Slot α β → J := Cut.Free.slot (pull L a) id g

omit [Algebra ℝ J] in
theorem slot_open (w : Multiset α) : slot L a g (.inl w) = L (w.map a).prod := by
  change L (substitute a (w.map (Cut.Free.token J ∘ id)).prod) = _
  rw [substitute_product]

omit [Algebra ℝ J] in
theorem slot_token (x : α → Leg) :
    slot L (token J ∘ x) g = Cut.Free.slot L x g := by
  funext i
  cases i with
  | inl w => exact slot_open _ _ _ _
  | inr b => rfl

def value (P : Program α β) : Space J :=
  substitute a (Cut.Free.value (algebraMap ℝ J) (pull L a) id g P)

theorem finish (P : Program α β) :
    L (value L a g P) = P.finish (algebraMap ℝ J) (slot L a g) :=
  Cut.Free.finish (algebraMap ℝ J) (pull L a) id g P

theorem erase [Fintype κ] (W : Wall α β κ) (P : Program α β) :
    value L a g (W.erase P) = value L a g P -
      ∑ i, (∑ j, g (W.key i j) * L (value L a g (W.outside j) * value L a g P)) •
        value L a g (W.inside i) := by
  unfold value
  rw [Cut.Free.erase,map_sub,map_sum]
  refine congrArg (_ - ·) (sum_congr rfl fun i _ => ?_)
  rw [map_smul]
  refine congrArg (· • _) (sum_congr rfl fun j _ => ?_)
  rw [pull,LinearMap.comp_apply,AlgHom.toLinearMap_apply,map_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Source
end
