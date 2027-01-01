module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pair

/-! The inverted endpoint lies within four times its cutting radius.
It therefore avoids the return pole whenever the whole outer
ball avoids it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Speed.Depth.Radial.Magnetic.Word
variable {κ J : Type} [Fintype κ] [CommRing J] [Algebra ℝ J]
  (b : Book κ) (L : Space J →ₗ[J] J) (D : Module.End J (κ → J))
  (B : Spacing) (q : Sphere)

open QFTInfra.Foundation (radius)

def usable (w z : Atlas.Space) (q : Sphere) (B : Spacing) (n : ℕ) :=
  ∀ y, QFTInfra.Foundation.radius (y - q.1) ≤ 4 * (q.2.val * B.val^n) → y ∈ Atlas.openDomain w z

omit [Fintype κ] in
theorem clear {z w : Atlas.Space} {n : ℕ} (hb : 1 ≤ B.val)
    (h : usable w z q B n) (i : ℕ) (hi : i < n+1) :
    Clear b w z (Book.sphere B q i) := by
  intro k a j
  apply h
  let y := Network.Flow.Pattern.inverted a.val
  change QFTInfra.Foundation.radius (q.1 + (q.2.val * B.val^i) • y.point j - q.1) ≤ _
  rw [add_sub_cancel_left,Stress.Geometry.radius_smul
    (mul_nonneg q.2.property.le (pow_nonneg B.property.le _)),mul_comm]
  exact mul_le_mul (Network.Flow.Pattern.inverted_high a.val j).2.le
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (Nat.le_of_lt_succ hi)) q.2.property.le)
    (mul_nonneg q.2.property.le (pow_nonneg B.property.le _)) (by norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed
end
