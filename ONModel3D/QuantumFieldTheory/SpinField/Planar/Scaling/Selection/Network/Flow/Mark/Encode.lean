module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Similar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Solitary

/-! Forget the units of a magnetic word by absorbing the scale of each leg in its coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark

open Speed.Depth.Radial.Magnetic.Word

variable (Δ : ℝ)

def fields : Multiplicative (Multiset Leg) →* Mobius.Table where
  toFun w := (w.toAdd.map (fieldAt Δ)).prod
  map_one' := by
    change ((0 : Multiset Leg).map (fieldAt Δ)).prod = 1
    rw [Multiset.map_zero,Multiset.prod_zero]
  map_mul' w v := by
    change ((w.toAdd + v.toAdd).map (fieldAt Δ)).prod =
      (w.toAdd.map (fieldAt Δ)).prod * (v.toAdd.map (fieldAt Δ)).prod
    rw [Multiset.map_add,Multiset.prod_add]

def encode : Space ℝ →ₐ[ℝ] Mobius.Table :=
  AddMonoidAlgebra.lift ℝ Mobius.Table (Multiset Leg) (fields Δ)

theorem encode_single (w : Multiset Leg) (r : ℝ) :
    encode Δ (AddMonoidAlgebra.single w r) = r • (w.map (fieldAt Δ)).prod := by
  rw [encode,AddMonoidAlgebra.lift_single]
  rfl

theorem encode_token (x : Leg) : encode Δ (token ℝ x) = fieldAt Δ x := by
  rw [token,Cut.Free.token,encode_single,one_smul,Multiset.map_singleton,Multiset.prod_singleton]

theorem encode_word (w : Family) :
    encode Δ (word ℝ w) = ∏ i, fieldAt Δ (w.2 i).pin := by
  simp only [word,map_prod,encode_token]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark
end
