module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Bridge.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Bridge.Range
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Bridge.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Multiplier.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Multiplier.Side

/-! Two separated vacuum tests imply that the physical and conditional
spaces coincide. This argument allows remainders in the ambient space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product

open MeasureTheory
open scoped InnerProductSpace

variable {I C X : Type*} [Fintype I] [MeasurableSpace C] [MeasurableSpace X]
  {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {q : Chart I C X}

namespace Bridge

variable (B : Bridge q H K)

variable [Nonempty I] {Z : Set (K →L[ℂ] K)} {x y : K}

theorem physical (h : B.Source Z) (s : B.Sample x) (t : B.Sample y)
    (ht : ⟪x - B.ι s.f, y⟫_ℂ = 0)
    (hp : ⟪x, y⟫_ℂ =
      ⟪B.p.toContinuousLinearMap.adjoint x, B.p.toContinuousLinearMap.adjoint y⟫_ℂ) :
    ∀ f, B.p (B.read f) = B.ι f := by
  apply B.physical_of_zero
  refine test_zero q.law _ s.f t.f s.positive t.positive B.loss_positive ?_ (s.mixed t ht hp)
  intro a ha
  exact (Commute.one_left _).sub_left (q.commute_all B.shadow h.side a ha)

theorem two (h : B.Source Z) (s : B.Sample x) (t : B.Sample y)
    (ht : ⟪x - B.ι s.f, y⟫_ℂ = 0)
    (hp : ⟪x, y⟫_ℂ =
      ⟪B.p.toContinuousLinearMap.adjoint x, B.p.toContinuousLinearMap.adjoint y⟫_ℂ) :
    ∃ U : q.space ≃ₗᵢ[ℂ] H, ∀ f, B.p (U f) = B.ι f :=
  ⟨B.identify h (B.physical h s t ht hp), B.physical_identify h (B.physical h s t ht hp)⟩

end Bridge

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product
end
