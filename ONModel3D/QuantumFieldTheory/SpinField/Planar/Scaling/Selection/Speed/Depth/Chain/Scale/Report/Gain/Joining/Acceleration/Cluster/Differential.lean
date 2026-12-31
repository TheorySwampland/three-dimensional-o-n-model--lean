module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster.Head
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster.Separate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle.Spatial

/-! The derivative on the full layer is the delayed
position-dependent sum plus the small operator on higher
supports. Both are computed from the same registered terms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster

open Filter
open scoped Topology


open scoped Classical
open Finset
variable {s d : ℕ} {q C L ε : ℝ}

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

open Register (fiber mem_fiber constant)
local notation "Input" => ℝ × Pair F u r

open Letter.Period.Magnetic.Packing (Grid)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Register (fine)
open Lag (Cut Collar)
variable {γ : ℝ} {y x : Site} {w : Collar F u r (r*δ/10) a}

variable (hp : Paid F η a m H ε q)

set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 650000

theorem tail_exact (z : Input) :
    tailMap g η hp z = residual g η hp z.2.1.2 := by
  let y : Input := (0,(0,z.2.1.2),0)
  have he := tail_same (x := z) (z := y) g η rfl hp
  rw [residual_apply,tailMap_apply,tailMap_apply]
  apply Prod.ext
  · apply lp.ext
    funext x
    rw [Bundle.assemble_small,Bundle.assemble_small]
    exact congrArg (Bundle.home x) (he _)
  apply lp.ext
  funext X
  rw [Bundle.assemble_large,Bundle.assemble_large]
  exact congrArg (Bundle.weight (q^2) X.val • ·) (he _)

theorem differential (hr : Slot.Room F u η γ) (w : Collar F u r (r*δ/10) a) (z : Input) :
    (expansion g η hp).series.terms 1 (fun _ => z) =
      (((Bundle.lattice m).advance (w.move hr) z.2.2),0) + residual g η hp z.2.1.2 := by
  rw [← tail_exact g η hp z,tailMap_apply]
  apply Prod.ext
  · apply lp.ext
    funext x
    rw [Bundle.Expansion.small]
    change Bundle.home x (coefficient g η q {x} 1 (fun _ => z)) =
      (Bundle.lattice m).advance (w.move hr) z.2.2 x +
        (Bundle.assemble (tail g η q) (sq_pos_of_pos (one_pos.trans_le hp.one)) hp.target.le (tail_bound g η hp) (fun _ => z)).1 x
    rw [coefficient_one g η hp,_root_.add_apply,map_add,head_small g η hr w,
      Bundle.children,Bundle.assemble_small]
  apply lp.ext
  funext X
  rw [Bundle.Expansion.large]
  change Bundle.weight (q^2) X.val • coefficient g η q X.val 1 (fun _ => z) =
    0 + (Bundle.assemble (tail g η q) (sq_pos_of_pos (one_pos.trans_le hp.one)) hp.target.le (tail_bound g η hp) (fun _ => z)).2 X
  rw [coefficient_one g η hp,head_large,zero_add,zero_add,Bundle.assemble_large]

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {U G : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] {n : ℕ}
    {hr : Slot.Room F u η γ} {c : Slot.Placement F u}

theorem first (p : Calibration.High.Panel hr c G U) (w : Collar F u r (r*δ/10) a)
    (z : Activity F u r) :
    (expansion g η hp).series.terms 1
      (fun _ => (0,z,Bundle.repeatAlong id (p.lift n) z.1)) =
      Multi.linear (Bundle.forward w p m n) (residual g η hp) z := by
  rw [differential g η hp hr w]
  change ((Bundle.lattice m).advance (w.move hr) (Bundle.repeatAlong id (p.lift n) z.1),0) +
      residual g η hp z.2 = (Bundle.forward w p m n z.1,0) + residual g η hp z.2
  refine congrArg (fun t => ((t,0) : Activity F u r) + residual g η hp z.2) (lp.ext ?_)
  funext y
  rw [Bundle.forward,Bundle.children,Bundle.children]
  rfl


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster
end
