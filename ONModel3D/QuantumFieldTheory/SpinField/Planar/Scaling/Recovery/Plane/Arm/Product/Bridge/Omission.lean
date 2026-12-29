module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Two
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Multiplier.Cyclic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Recover.Pullback

/-! The vacuum and the independent reference give the same null events
away from a cyclic hole. The microscopic event need not preserve either
of the two embedded sectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product

open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Recover (pullback pullback_inner)
open MeasureTheory
open scoped InnerProductSpace

variable {I C X : Type*} [Fintype I] [MeasurableSpace C] [MeasurableSpace X]
  {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {q : Chart I C X}

namespace Bridge

variable (B : Bridge q H K)

variable [Nonempty I] (U : q.space ≃ₗᵢ[ℂ] H) (hu : ∀ f, B.p (U f) = B.ι f)
  {Ω : H} {A : VonNeumannAlgebra H} (hc : DenseRange (fun T : A => T.val Ω))
  (R : K →L[ℂ] K)

omit [Nonempty I] in
include hu hc in
theorem reference_zero (ha : pullback B.p (R.adjoint * R) ∈ A.commutant)
    (hz : R (B.p Ω) = 0) (f : q.space) : R (B.ι f) = 0 := by
  have hΩ : pullback B.p (R.adjoint * R) Ω = 0 := by
    change B.p.toContinuousLinearMap.adjoint (R.adjoint (R (B.p Ω))) = 0
    rw [hz, map_zero, map_zero]
  have h := vanish_of_cyclic Ω (A : Set (H →L[ℂ] H)) hc _ (fun T hT =>
    VonNeumannAlgebra.mem_commutant_iff.mp ha T hT) hΩ
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [← R.adjoint_inner_right, ← hu]
  change ⟪B.p (U f), (R.adjoint * R) (B.p (U f))⟫_ℂ = 0
  rw [← pullback_inner, h, zero_apply, inner_zero_right]

omit [CompleteSpace H] in
include hu in
theorem vacuum_zero (hR : ∀ i s hs, Commute (pullback B.ι (R.adjoint * R)) (q.side i s hs))
    (f : q.space) (hf : ∀ᵐ z ∂q.law, 0 < (f z).re ∧ (f z).im = 0)
    (hz : R (B.ι f) = 0) (v : H) : R (B.p v) = 0 := by
  let T := pullback B.ι (R.adjoint * R)
  have hp (u : q.space) : ⟪u,T u⟫_ℂ = ⟪R (B.ι u), R (B.ι u)⟫_ℂ := by
    rw [← R.adjoint_inner_right]
    exact pullback_inner B.ι _ u u
  have ht : T = 0 := by
    refine test_zero q.law T f f hf hf (fun u => ?_) (q.commute_all T hR) ?_
    · rw [hp]
      exact ⟨inner_self_nonneg (𝕜 := ℂ), inner_self_im (𝕜 := ℂ) _⟩
    · rw [hp, hz, inner_zero_right]
  obtain ⟨x, rfl⟩ := U.surjective v
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [hu, ← hp, ht, zero_apply, inner_zero_right]

include hu hc in
theorem same_null (ha : pullback B.p (R.adjoint * R) ∈ A.commutant)
    (hR : ∀ i s hs, Commute (pullback B.ι (R.adjoint * R)) (q.side i s hs)) :
    R (B.p Ω) = 0 ↔ R (B.ι (Lp.const 2 q.law 1)) = 0 := by
  constructor
  · exact fun h => B.reference_zero U hu hc R ha h _
  · intro h
    refine B.vacuum_zero U hu R hR _ ?_ h Ω
    filter_upwards [Lp.coeFn_const 2 q.law (1 : ℂ)] with z hz
    rw [hz]
    exact ⟨zero_lt_one, rfl⟩

end Bridge

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product
end
