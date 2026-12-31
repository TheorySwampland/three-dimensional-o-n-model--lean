module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster.Match

/-! At fixed output size, the enumeration is carried to
a translated fiber. Absolute convergence then allows the
size index to be summed in the space of operators. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster

open Filter
open scoped Topology


open scoped Classical
open Finset
variable {s d y : ℕ} {q C L ε : ℝ}

open Network Network.Flow
open Network.Flow.Slot (Mass Local scale)
open Letter.Period.Magnetic (N)
open Support (Space Fiber)
open Acceleration.Bundle (Pair Activity)
open Register (Packet Geometry Isolated anchor output size width_real)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
variable {κ : Type} {F : Frame κ} {u r H δ : ℝ}
    {a m : ℕ} {X Y : Finset Site} {D : Finset (Finset Site)}

variable (g : Scheme F u r H δ m a) (η : Wide) (h : Packet H D)
open Register (move_card isolated_move)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Support (displace)
variable {z : Site} {X' Y' : Finset Site}

variable {x : Pair F u r} (hx : x.1 ∈ Bundle.homogeneous F u r (q^2))
    (hx' : x.2 ∈ Bundle.flat Site (Mass F u))
open Register (fiber)
variable {Y₁ : Finset Site}
include hx hx'

theorem layer_slide (e : Register.shift z Y = Y₁) (hy : Y.Nonempty) (d s : ℕ) :
    layer g η q Y₁ d s (fun _ => ((0:ℝ),x)) =
      displace e (layer g η q Y d s (fun _ => ((0:ℝ),x))) := by
  subst Y₁
  have hi : Function.Injective (Register.move m z) :=
    Function.LeftInverse.injective (Register.move_cancel m z)
  rw [layer,layer,Register.anchor_shift z hy,Register.fiber_shift,sum_image hi.injOn,
    _root_.sum_apply,_root_.sum_apply,map_sum]
  exact sum_congr rfl fun D _ => contribution_slide g η hx hx' (z := z) rfl D d

set_option synthInstance.maxHeartbeats 140000 in
set_option maxHeartbeats 650000 in
theorem coefficient_slide (hp : Paid F η a m H ε q) (e : Register.shift z Y = Y₁)
    (hy : Y.Nonempty) (d : ℕ) :
    coefficient g η q Y₁ d (fun _ => ((0:ℝ),x)) =
      displace e (coefficient g η q Y d (fun _ => ((0:ℝ),x))) := by
  let v : Fin d → ℝ × Pair F u r := fun _ => ((0:ℝ),x)
  have hl := ContinuousMultilinearMap.hasSum_eval (converges g η hp Y₁ d).1.hasSum v
  have hr := (ContinuousMultilinearMap.hasSum_eval (converges g η hp Y d).1.hasSum v).mapL
    (displace e)
  exact hl.unique (hr.congr_fun fun s => layer_slide g η hx hx' e hy d s)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster
end
