module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Two
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Weighted

/-! The bounded reset reads have no escaping output.
The product identity therefore suffices to place every conditional
function in the physical subspace. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product

open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply (Reduces Local)
open MeasureTheory
open scoped InnerProductSpace

variable {I C X : Type*} [Fintype I] [MeasurableSpace C] [MeasurableSpace X]
  {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {q : Chart I C X}

namespace Bridge

variable (B : Bridge q H K)

variable [Nonempty I] {Z : Set (K →L[ℂ] K)} {M D E : VonNeumannAlgebra H}
    {T W R S : K →L[ℂ] K}

theorem from_weighted (h : B.Source Z)
    (hTW : Local B.p M W T) (hr : Reduces B.p D R) (hs : Reduces B.p E S)
    (hrw : Commute R W) (hst : Commute S T) (hrs : Commute R S)
    (ht : IsSelfAdjoint T) (hr' : IsSelfAdjoint R)
    (Ω : H) (f g : q.space)
    (hf : ∀ᵐ z ∂q.law, 0 < (f z).re ∧ (f z).im = 0)
    (hg : ∀ᵐ z ∂q.law, 0 < (g z).re ∧ (g z).im = 0)
    (ha : (R * T * R) (B.p Ω) = B.ι f) (hb : (S * W * S) (B.p Ω) = B.ι g) :
    ∀ u, B.p (B.read u) = B.ι u := by
  let a : B.Sample (B.ι f) := ⟨f, hf, fun _ => rfl, fun _ => rfl⟩
  let b : B.Sample (B.ι g) := ⟨g, hg, fun _ => rfl, fun _ => rfl⟩
  refine B.physical h a b ?_ ?_
  · change ⟪B.ι f - B.ι f, B.ι g⟫_ℂ = 0
    rw [sub_self, inner_zero_left]
  · rw [← ha, ← hb]
    exact Reset.weighted_inner hTW hr hs hrw hst hrs ht hr' Ω Ω

end Bridge

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product
end
