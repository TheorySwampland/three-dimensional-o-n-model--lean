module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Symmetry.Signed

/-! Substitute an open state at each letter. A signed color permutation permutes the indices and multiplies each source letter by its sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark

open Speed.Depth.Radial.Magnetic.Word
open Recovery.Letter.Restart.Symmetry (Signed)

section

variable {α J : Type} [CommRing J] (a : α → Space J)

def liftLeg : Multiplicative (Multiset α) →* Space J where
  toFun w := (w.toAdd.map a).prod
  map_one' := by
    change ((0 : Multiset α).map a).prod = 1
    rw [Multiset.map_zero,Multiset.prod_zero]
  map_mul' w v := by
    change ((w.toAdd + v.toAdd).map a).prod = (w.toAdd.map a).prod * (v.toAdd.map a).prod
    rw [Multiset.map_add,Multiset.prod_add]

def substitute : Cut.Free.Space J α →ₐ[J] Space J :=
  AddMonoidAlgebra.lift J (Space J) (Multiset α) (liftLeg a)

theorem substitute_single (w : Multiset α) (r : J) :
    substitute a (AddMonoidAlgebra.single w r) = r • (w.map a).prod := by
  rw [substitute,AddMonoidAlgebra.lift_single]
  rfl

theorem substitute_product (w : Multiset α) :
    substitute a (w.map (Cut.Free.token J ∘ id)).prod = (w.map a).prod := by
  rw [Cut.Free.product,Multiset.map_id,substitute_single,one_smul]

end

variable (J : Type) [CommRing J] [Algebra ℝ J] (g : Signed (Fin 2))

def signedLeg (x : Leg) : Space J :=
  algebraMap ℝ J (g.sign x.2.2) • token J (x.1,x.2.1,g.perm x.2.2)

def sign : Space J →ₐ[J] Space J := substitute (signedLeg J g)

theorem sign_single (w : Multiset Leg) (r : J) :
    sign J g (AddMonoidAlgebra.single w r) = r • (w.map (signedLeg J g)).prod :=
  substitute_single _ _ _

theorem sign_token (x : Leg) :
    sign J g (token J x) = algebraMap ℝ J (g.sign x.2.2) • token J (x.1,x.2.1,g.perm x.2.2) := by
  rw [token,Cut.Free.token,sign_single,one_smul,Multiset.map_singleton,Multiset.prod_singleton]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark
end
