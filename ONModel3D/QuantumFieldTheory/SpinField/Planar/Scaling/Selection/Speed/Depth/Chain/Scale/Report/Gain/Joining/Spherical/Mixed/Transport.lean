module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Erase

/-! Act directly on the free algebra of magnetic legs. This moves
the legs of an endpoint pattern without rounding their centers or
discarding the tangent unit of any leg. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Speed.Depth.Radial.Magnetic.Word
variable (J : Type) [CommRing J]

def letters (z w : Atlas.Space) : Multiset Leg →+ Multiset Leg where
  toFun := Multiset.map (leg z w)
  map_zero' := Multiset.map_zero _
  map_add' := Multiset.map_add _

def lift (z w : Atlas.Space) : Space J →ₐ[J] Space J :=
  AddMonoidAlgebra.mapDomainAlgHom J J (letters z w)

theorem lift_token (z w : Atlas.Space) (t : Leg) :
    lift J z w (token J t) = token J (leg z w t) := by
  change AddMonoidAlgebra.mapDomain (letters z w) (AddMonoidAlgebra.single {t} 1) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  change AddMonoidAlgebra.single (({t} : Multiset Leg).map (leg z w)) 1 = _
  rw [Multiset.map_singleton]
  rfl

def place (z w : Atlas.Space) (x : Family) : Family :=
  ⟨x.1,item z w ∘ x.2⟩

theorem lift_word (z w : Atlas.Space) (x : Family) :
    lift J z w (word J x) = word J (place z w x) := by
  rw [word,map_prod]
  unfold place word
  refine prod_congr rfl fun i _ => ?_
  rw [lift_token]
  dsimp only [Function.comp_apply]
  cases x.2 i <;> rfl

def move (z w : Atlas.Space) (q : Sphere) : Sphere :=
  (Atlas.change z w q.1,scale z w q.1*q.2)

theorem move_sphere (z w : Atlas.Space) (q : Sphere) (B : Spacing) (n : ℕ) :
    move z w (Book.sphere B q n) = Book.sphere B (move z w q) n :=
  Prod.ext rfl (Subtype.ext (mul_assoc _ _ _).symm)

theorem inverse_leg {z w : Atlas.Space} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) {x : Leg}
    (h : x.1 ∈ Atlas.openDomain z w) : leg w z (leg z w x) = x := by
  simp only [leg,compose hz hw h,scale_two hz hw h,change_self,
    scale_self,Prod.mk.eta]

theorem inverse_word {z w : Atlas.Space} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) {x : Family}
    (h : ∀ i, (x.2 i).pin.1 ∈ Atlas.openDomain z w) :
    lift J w z (lift J z w (word J x)) = word J x := by
  rw [word,map_prod,map_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [lift_token,lift_token,inverse_leg hz hw (h i)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed
end
