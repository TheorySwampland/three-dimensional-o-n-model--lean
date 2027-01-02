module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.System

/-! Read every occurrence of a marked leg in the common finite law.
The label carries its own reference unit. Equal labels in a multiset
contribute repeated factors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb

open Network Network.Flow Network.Flow.Mark TreeJet
open WordJet (Direction)
open scoped Classical

variable {Ω : Type}

def letters (V : Leg → Ω → Direction) : Multiplicative (Multiset Leg) →* (Ω → Direction) where
  toFun w := (w.toAdd.map V).prod
  map_one' := by
    change ((0 : Multiset Leg).map V).prod = 1
    rw [Multiset.map_zero,Multiset.prod_zero]
  map_mul' w v := by
    change ((w.toAdd+v.toAdd).map V).prod = (w.toAdd.map V).prod * (v.toAdd.map V).prod
    rw [Multiset.map_add,Multiset.prod_add]

def place (V : Leg → Ω → Direction) : Space Direction →ₐ[Direction] (Ω → Direction) :=
  AddMonoidAlgebra.lift Direction (Ω → Direction) (Multiset Leg) (letters V)

theorem place_single (V : Leg → Ω → Direction) (w : Multiset Leg) (a : Direction) :
    place V (AddMonoidAlgebra.single w a) = a • (w.map V).prod := by
  rw [place,AddMonoidAlgebra.lift_single]
  rfl

theorem place_token (V : Leg → Ω → Direction) (z : Leg) :
    place V (token Direction z) = V z := by
  rw [token,Cut.Free.token,place_single,one_smul,Multiset.map_singleton,Multiset.prod_singleton]

theorem place_word (V : Leg → Ω → Direction) (w : Flow.Family) :
    place V (word Direction w) = ∏ j, V (w.2 j).pin := by
  simp only [word,map_prod,place_token]

variable [Fintype Ω] (Q : Model Ω) (V : Leg → Ω → Direction)

def reader : Space Direction →ₗ[Direction] Direction :=
  Cut.Free.functional (fun w : Multiset Leg => Q.law (w.map V).prod)

theorem reader_word (w : Multiset Leg) :
    reader Q V ((w.map (token Direction)).prod) = Q.law (w.map V).prod := by
  have ht := Cut.Free.functional_product (fun s : Multiset Leg => Q.law (s.map V).prod) id w
  rw [Multiset.map_id] at ht
  exact ht

theorem reader_apply (X : Space Direction) :
    reader Q V X = Q.law (place V X) := by
  have h : reader Q V = (Relay.pairing Q 1).comp (place V).toLinearMap := by
    apply LinearMap.ext
    intro z
    induction z using AddMonoidAlgebra.induction_on with
    | of w =>
      change Cut.Free.functional (fun s : Multiset Leg => Q.law (s.map V).prod)
        (AddMonoidAlgebra.single w 1) = Q.law (1 * place V (AddMonoidAlgebra.single w 1))
      rw [Cut.Free.functional_single,place_single,one_smul,one_mul,one_mul]
    | add _ _ h₁ h₂ => rw [map_add,map_add,h₁,h₂]
    | smul _ _ h₁ => rw [map_smul,map_smul,h₁]
  rw [h]
  change Q.law (1 * place V X) = _
  rw [one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb
end
