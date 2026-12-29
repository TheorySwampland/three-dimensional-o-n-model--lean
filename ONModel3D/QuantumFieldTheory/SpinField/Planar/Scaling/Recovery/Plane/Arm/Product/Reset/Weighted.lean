module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Reduce

/-! Bounded side weights preserve the separated product identity.
The weights reduce the physical sector and commute with the opposite
reset. Neither weight needs to belong to a smaller local algebra. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Reset

open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply (Reduces Local)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Recover (pullback pullback_inner pullback_star)
open scoped InnerProductSpace

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {p : H →ₗᵢ[ℂ] K} {M D E : VonNeumannAlgebra H} {X Y R S : K →L[ℂ] K}

theorem weighted_product (h : Local p M Y X) (hr : Reduces p D R) (hs : Reduces p E S)
    (hry : Commute R Y) (hsx : Commute S X) (hrs : Commute R S) :
    pullback p ((R * X * R) * (S * Y * S)) =
      pullback p (R * X * R) * pullback p (S * Y * S) := by
  have h₃ : pullback p (R * X * R * Y) =
      pullback p (R * X * R) * pullback p Y := by
    have htr : pullback p Y * pullback p R = pullback p R * pullback p Y := by
      rw [← hr.right, ← hr.left, hry.eq]
    rw [mul_assoc, hry.eq, ← mul_assoc, hr.right, hr.right, mul_assoc, hr.left,
      h.product, hr.left, mul_assoc, mul_assoc, mul_assoc, htr, mul_assoc]
  have hc : Commute (R * X * R) S := (hrs.mul_left hsx.symm).mul_left hrs
  have hp : pullback p S * pullback p (R * X * R) =
      pullback p (R * X * R) * pullback p S := by
    rw [← hs.left, ← hs.right, hc.eq]
  let A := R * X * R
  have he : A * (S * Y * S) = S * (A * Y) * S := by
    rw [← mul_assoc, ← mul_assoc, hc.eq, mul_assoc S]
  change pullback p (A * (S * Y * S)) = pullback p A * pullback p (S * Y * S)
  rw [he, hs.right, hs.left, h₃, hs.right, hs.left,
    ← mul_assoc (pullback p S), hp]
  simp only [A, mul_assoc]

theorem weighted_inner (h : Local p M Y X) (hr : Reduces p D R) (hs : Reduces p E S)
    (hry : Commute R Y) (hsx : Commute S X) (hrs : Commute R S)
    (hx : IsSelfAdjoint X) (hr' : IsSelfAdjoint R) (x y : H) :
    ⟪(R * X * R) (p x), (S * Y * S) (p y)⟫_ℂ =
      ⟪pullback p (R * X * R) x, pullback p (S * Y * S) y⟫_ℂ := by
  have ha : star (R * X * R) = R * X * R := by
    rw [star_mul, star_mul, hx.star_eq, hr'.star_eq, mul_assoc]
  rw [← ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.star_eq_adjoint, ha, ← mul_apply_eq_comp,
    ← pullback_inner, weighted_product h hr hs hry hsx hrs,
    mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.star_eq_adjoint, ← pullback_star, ha]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Reset
