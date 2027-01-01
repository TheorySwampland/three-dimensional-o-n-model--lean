module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Occurrence
import Mathlib.Tactic.Linarith

/-! Moving an inner packet back from the common chart fixes its
entire state after a round trip. Only the outward printed fronts
and the input state occur in this assertion. -/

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

variable {z w u : Atlas.Space}

local notation "rad" => QFTInfra.Foundation.radius

theorem transfer_leg (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) {x : Leg}
    (hx : x.1 ∈ Atlas.openDomain u w) :
    leg w z (leg u w x) = leg u z x := by
  simp only [leg,compose hu hw hx,scale_two hu hw hx]

omit [Fintype κ] [Algebra ℝ J] in
theorem transfer_word (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) {x : Family}
    (hx : ∀ i, (x.2 i).pin.1 ∈ Atlas.openDomain u w) :
    lift J w z (lift J u w (word J x)) = lift J u z (word J x) := by
  rw [word,map_prod,map_prod,map_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [lift_token,lift_token,lift_token,transfer_leg hu hw (hx i)]

omit [Fintype κ] in
theorem transfer_front (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (hb : 1 ≤ B.val) {n : ℕ} (h : usable u w q B n)
    (i : ℕ) (hi : i ≤ n) (k : κ) :
    lift J w z (lift J u w (b.front J (Book.sphere B q i) k)) =
      lift J u z (b.front J (Book.sphere B q i) k) := by
  rw [Book.front,map_sum,map_sum,map_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [map_smul,map_smul,map_smul]
  refine congrArg (_ • ·) (transfer_word (J := J) hu hw ?_)
  intro j
  apply h
  let y := Network.Flow.Pattern.direct a.val
  have he : rad (y.point j) ≤ 4 :=
    (a.val.property j).2.le.trans (b.small.trans (by norm_num))
  change rad (q.1 + (q.2.val * B.val^i) • y.point j - q.1) ≤ _
  rw [add_sub_cancel_left,Stress.Geometry.radius_smul
    (mul_nonneg q.2.property.le (pow_nonneg B.property.le _)),mul_comm]
  exact mul_le_mul he
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb hi) q.2.property.le)
    (mul_nonneg q.2.property.le (pow_nonneg B.property.le _)) (by norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed
end
