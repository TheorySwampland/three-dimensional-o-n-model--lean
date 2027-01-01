module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Front

/-! Reversibility survives each projection. No invariance under
transport of an independent abstract functional is required. -/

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

def returns (w z : Atlas.Space) (x : Space J) :=
  lift J z w (lift J w z x) = x

omit [Fintype κ] [Algebra ℝ J] in
theorem returns_prod {ι : Type} (d : Finset ι) (x : ι → Space J)
    (h : ∀ i ∈ d, returns w z (x i)) : returns w z (∏ i ∈ d, x i) := by
  rw [returns,map_prod,map_prod]
  exact prod_congr rfl h

theorem return_projection {x : Space J} (hx : returns w z x)
    (hf : ∀ i, returns w z (lift J u w (b.front J q i))) :
    returns w z (project b L D w u q x) := by
  unfold returns at hx
  unfold returns project strips
  rw [map_sub,map_sub,hx]
  refine congrArg (x - ·) ?_
  rw [map_sum,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul,map_smul]
  exact congrArg (_ • ·) (hf i)

theorem return_chain (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (hz : ‖z‖ = 1)
    (hb : 1 ≤ B.val) {n : ℕ} (h : usable u w q B n) (h' : usable u z q B n)
    {x : Space J} (hx : returns w z x) (m : ℕ) (hm : m ≤ n+1) :
    returns w z (chain b L D B w u q x m) := by
  induction m with
  | zero => exact hx
  | succ m ih =>
    rw [chain]
    refine return_projection b L D _ (ih (Nat.le_of_succ_le hm)) (fun i => ?_)
    unfold returns
    rw [transfer_front b B q hu hw hb h m (Nat.le_of_succ_le_succ hm),
      transfer_front b B q hu hz hb h' m (Nat.le_of_succ_le_succ hm)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed
end
