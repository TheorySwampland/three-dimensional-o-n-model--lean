module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Bridge.Range
public import Mathlib.Analysis.VonNeumannAlgebra.Basic

/-! The physical Hilbert space in conditional coordinates.
The vacuum support cuts out the entire magnetic subspace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product

open MeasureTheory

variable {I C X : Type*} [Fintype I] [MeasurableSpace C] [MeasurableSpace X]
    {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {q : Chart I C X} {Ω : H} {j : E →ₗᵢ[ℂ] H}

/-- Physical coordinates, including the support of the magnetic image. -/
structure Coordinates (q : Chart I C X) (Ω : H) (j : E →ₗᵢ[ℂ] H) where
  U : q.space ≃ₗᵢ[ℂ] H
  vacuum : ∀ᵐ z ∂q.law, (U.symm Ω) z ≠ 0 ↔ z ∈ q.event
  support : ∀ f, U f ∈ Set.range j ↔ ∀ᵐ z ∂q.law, z ∉ q.event → f z = 0

variable [CompleteSpace H]

def Coordinates.In (e : Coordinates q Ω j) (D : VonNeumannAlgebra H) : Prop :=
  ∀ f hf hb, e.U.conjStarAlgEquiv (multiplier q.law f hf hb) ∈ D

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (B : Bridge q H K) {Z : Set (K →L[ℂ] K)}

def Bridge.coordinates (h : B.Source Z) (he : ∀ f, B.p (B.read f) = B.ι f)
    (v : q.space) (hv : B.p Ω = B.ι v) (hs : ∀ᵐ z ∂q.law, v z ≠ 0 ↔ z ∈ q.event)
    (hm : ∀ f, B.ι f ∈ Set.range (B.p.comp j) ↔ ∀ᵐ z ∂q.law, z ∉ q.event → f z = 0) :
    Coordinates q Ω j where
  U := B.identify h he
  vacuum := by
    have hU : B.identify h he v = Ω :=
      B.p.injective ((B.physical_identify h he v).trans hv.symm)
    rwa [← hU, LinearIsometryEquiv.symm_apply_apply]
  support := B.support h he j hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product
end
