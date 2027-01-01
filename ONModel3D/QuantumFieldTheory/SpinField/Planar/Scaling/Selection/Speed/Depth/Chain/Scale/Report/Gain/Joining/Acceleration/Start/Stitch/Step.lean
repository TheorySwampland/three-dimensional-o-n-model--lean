module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch.Branch

/-! The opened state, its stored inside response and both oriented edge terms transport through the same cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch

open Finset Network Network.Flow Network.Flow.Mark
open Letter.Period.Magnetic.Insertion.Tree (Branch Wall Template)
open Spherical Spherical.Mixed
open Spherical.Mixed.Magnetic (Carries Compatible allowed)
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

variable {κ J ι : Type} [CommRing J] {z w u : Atlas.Space}
    {x y : Branch (Space J) ι} {a : J} {h t : Space J}
    {L H P : Space J →ₗ[J] J}

theorem carry_density (hp : Compatible H (a • induced P z w) z w) (hx : Carries z w h t) :
    H h = a * P t := by
  have he := (hp.apply hx.1).symm
  rw [LinearMap.smul_apply,smul_eq_mul,induced,LinearMap.comp_apply,
    AlgHom.toLinearMap_apply,hx.2] at he
  exact he

namespace Matched

variable (hx : Matched z w a x y) (hl : Compatible L (induced L z w) z w)
    (hp : Compatible H (a • induced P z w) z w)
include hx hl hp

theorem root :
    (Template.read L H).root x = a * (Template.read L P).root y := by
  change H x.openPart + L x.closed = a * (P y.openPart + L y.closed)
  rw [carry_density hp hx.openPart,hx.closed.value hl,map_smul,smul_eq_mul,mul_add]

theorem edge (i : ι) :
    (Template.read L H).edge x i = a * (Template.read L P).edge y i := by
  change H (x.first i) + L (x.second i) = a * (P (y.first i) + L (y.second i))
  rw [carry_density hp (hx.first i),(hx.second i).value hl,map_smul,smul_eq_mul,mul_add]

theorem derivative :
    (Template.read L H).total x = a * (Template.read L P).total y := by
  change H x.base + L x.total = a * (P y.base + L y.total)
  rw [carry_density hp hx.base,hx.total.value hl,map_smul,smul_eq_mul,mul_add]

end Matched

structure Step (z w : Atlas.Space) (a : J) (c d : Wall (Space J)) : Prop where
  erase : ∀ {h t}, Carries z w h t → Carries z w (c.erase h) (d.erase t)
  weighted : ∀ {h t}, Carries z w h (a • t) → Carries z w (c.erase h) (a • d.erase t)
  inside : ∀ {h t}, Carries z w h t → Carries z w (c.inside h) (a • d.inside t)
  inverse : ∀ {h t}, Carries z w h t → Carries z w (c.inverse h) (a • d.inverse t)

namespace Step

variable {c d : Wall (Space J)} (s : Step z w a c d)
include s

theorem first (k : Bool) (hx : Carries z w h t) :
    Carries z w (c.first k h) (d.first k t) := by
  cases k
  · exact carry_zero
  exact (s.erase hx).sub hx

theorem across (k : Bool) (hx : Carries z w h t) :
    Carries z w (c.across k h) (d.across k t) := by
  cases k
  · exact s.erase hx
  exact hx

theorem second (k : Bool) (hx : Carries z w h t) :
    Carries z w (c.second k h) (a • d.second k t) := by
  rw [Wall.second,Wall.second,smul_add]
  refine carry_add (s.inverse hx) ?_
  cases k
  · exact s.inside hx
  simp only [ite_true,smul_zero]
  exact carry_zero

theorem carry (k : Bool) {p q : Space J} (hx : Carries z w h t) (hv : Carries z w p (a • q)) :
    Carries z w (c.carry k h p) (a • d.carry k t q) := by
  rw [Wall.carry,Wall.carry,smul_add]
  refine carry_add (s.weighted hv) ?_
  cases k
  · simp only [Bool.false_eq_true,ite_false,smul_zero]
    exact carry_zero
  exact s.inside hx

theorem pass (k : Bool) (i : ι) (hx : Matched z w a x y) :
    Matched z w a (c.pass k i x) (d.pass k i y) := by
  refine ⟨s.erase hx.base,carry_add (s.across k hx.missing) (s.first k hx.base),?_,?_,?_,?_⟩
  · exact s.carry k hx.openPart hx.closed
  · simp only [Wall.pass,smul_add]
    exact carry_add (carry_add (s.weighted hx.total) (s.inside hx.base)) (s.inverse hx.base)
  · intro j
    simp only [Wall.pass]
    refine carry_add (s.across k (hx.first j)) ?_
    split
    · exact s.first k hx.base
    exact carry_zero
  intro j
  simp only [Wall.pass,smul_add]
  refine carry_add (s.carry k (hx.first j) (hx.second j)) ?_
  split
  · exact s.second k hx.base
  rw [smul_zero]
  exact carry_zero

end Step

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch
end
