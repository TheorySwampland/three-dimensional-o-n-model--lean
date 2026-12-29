module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Bridge

/-! A vacuum reset in the ambient space may have an escaping remainder.
Its bounded-coordinate part pairs correctly against both sectors.
A mixed pairing only has to discard one further remainder. -/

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

structure Sample (x : K) where
  f : q.space
  positive : ∀ᵐ z ∂q.law, 0 < (f z).re ∧ (f z).im = 0
  physical : ∀ ξ, ⟪x, B.p ξ⟫_ℂ = ⟪B.ι f, B.p ξ⟫_ℂ
  conditional : ∀ g, ⟪x, B.ι g⟫_ℂ = ⟪B.ι f, B.ι g⟫_ℂ

variable {B} {x y : K}

theorem Sample.compress (s : B.Sample x) :
    B.p.toContinuousLinearMap.adjoint x = B.read s.f := by
  apply ext_inner_right ℂ
  intro ξ
  rw [ContinuousLinearMap.adjoint_inner_left, B.read_inner]
  exact s.physical ξ

/-- Two separated preparations test the loss of the conditional coordinates
under the physical projection. -/
theorem Sample.mixed (s : B.Sample x) (t : B.Sample y)
    (ht : ⟪x - B.ι s.f, y⟫_ℂ = 0)
    (hp : ⟪x, y⟫_ℂ =
      ⟪B.p.toContinuousLinearMap.adjoint x, B.p.toContinuousLinearMap.adjoint y⟫_ℂ) :
    ⟪s.f, (1 - B.shadow) t.f⟫_ℂ = 0 := by
  have h : ⟪B.ι s.f, y⟫_ℂ = ⟪B.ι s.f, B.ι t.f⟫_ℂ := by
    rw [← inner_conj_symm, t.conditional, inner_conj_symm]
  rw [inner_sub_left, h, B.ι.inner_map_map, hp, s.compress, t.compress] at ht
  change ⟪s.f, t.f - B.shadow t.f⟫_ℂ = 0
  rw [inner_sub_right, B.shadow_inner]
  exact sub_eq_zero.mpr (sub_eq_zero.mp ht).symm

variable (B)

theorem loss (f g : q.space) :
    ⟪f, (1 - B.shadow) g⟫_ℂ = ⟪B.ι f - B.p (B.read f), B.ι g - B.p (B.read g)⟫_ℂ := by
  change ⟪f, g - B.shadow g⟫_ℂ = _
  rw [inner_sub_right, B.shadow_inner, inner_sub_left, inner_sub_right, inner_sub_right,
    B.ι.inner_map_map, B.p.inner_map_map, ← B.read_inner, ← B.inner_read,
    sub_self, sub_zero]

theorem loss_positive (f : q.space) :
    0 ≤ (⟪f, (1 - B.shadow) f⟫_ℂ).re ∧ (⟪f, (1 - B.shadow) f⟫_ℂ).im = 0 := by
  rw [B.loss]
  exact ⟨inner_self_nonneg (𝕜 := ℂ), inner_self_im (𝕜 := ℂ) _⟩

theorem physical_of_zero (h : 1 - B.shadow = 0) (f : q.space) :
    B.p (B.read f) = B.ι f := by
  have hz := B.loss f f
  rw [h, zero_apply, inner_zero_right] at hz
  exact (sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℂ)).mp hz.symm)).symm

end Bridge

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product
end
