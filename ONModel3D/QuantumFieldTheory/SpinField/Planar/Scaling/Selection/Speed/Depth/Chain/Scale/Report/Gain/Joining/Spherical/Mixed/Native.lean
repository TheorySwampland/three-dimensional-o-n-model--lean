module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Round

/-! Evaluate a transported packet in its native coordinates. The
induced scalar acts on unchanged inner entries while the active
front is returned using its actual printed support. -/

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

variable {w z : Atlas.Space}

omit [Fintype κ] in
theorem front_fixed (z : Atlas.Space) (i : κ) :
    lift J z z (b.front J q i) = b.front J q i := by
  rw [Book.front,map_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [map_smul,lift_word]
  have he (a : Family) : place z z a = a := by
    cases a
    simp [place,Function.comp_def,item_self]
  rw [he]

theorem packet_returns (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (hb : 1 ≤ B.val) {n : ℕ} (hu : usable z w q B n) {x : Space J} (hx : returns z w x)
    (m : ℕ) (hm : m ≤ n+1) : returns z w (b.packet L D B q x m) := by
  induction m with
  | zero => exact hx
  | succ m ih =>
    rw [returns,Book.packet,Book.erase,map_sub,map_sub,show lift J w z
      (lift J z w (b.packet L D B q x m)) = b.packet L D B q x m from ih (Nat.le_of_succ_le hm)]
    refine congrArg (_ - ·) ?_
    rw [map_sum,map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul,map_smul,transfer_front b B q hz hw hb hu m (Nat.le_of_succ_le_succ hm),front_fixed]

theorem fetched (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (hb : 1 ≤ B.val) {n : ℕ} (hu : usable z w q B n) {x : Space J} (hx : returns w z x) :
    lift J w z (chain b L D B w z q x (n+1)) =
      b.packet (induced L z w) D B q (lift J w z x) (n+1) := by
  have hi : returns z w (lift J w z x) := congrArg (lift J w z) hx
  have he := chain_apply b L D B w z q (lift J w z x) (n+1)
  rw [show lift J z w (lift J w z x) = x from hx] at he
  rw [he]
  exact packet_returns b _ D B q hz hw hb hu hi _ le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed
end
