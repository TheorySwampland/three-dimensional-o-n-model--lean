module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Match
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.At
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster.Covariance

/-! Carry the probabilities with their marked packets in every
finite degree, then sum in the space of multilinear maps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw

open Filter Finset Acceleration
open scoped Classical Topology
open Network Network.Flow
open Acceleration.Support (Space)
open Acceleration.Bundle (Pair)
open Acceleration.Register (Packet size anchor constant)
open Acceleration.Cluster (Scheme Paid entry site overhead overhead_one)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {s d : ℕ} {q C L ε : ℝ}
    {κ : Type} {F : Frame κ} {u r H δ : ℝ}
    {a m : ℕ} {X Y : Finset Site} {D : Finset (Finset Site)}
    (g : Scheme F u r H δ m a) (η : Wide) (h : Packet H D)

open Register (move_card)
open Network.Flow.Slot (Mass)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Acceleration.Support (displace)

variable {z : Site} {Y₁ : Finset Site}
    {x : Pair F u r} (hx : x.1 ∈ Bundle.homogeneous F u r (q^2))
    (hx' : x.2 ∈ Bundle.flat Site (Mass F u))

include hx hx'

theorem layer_slide (e : Register.shift z Y = Y₁) (hy : Y.Nonempty) (d s : ℕ) :
    layer g η q Y₁ d s (fun _ => ((0:ℝ),x)) =
      displace e (layer g η q Y d s (fun _ => ((0:ℝ),x))) := by
  subst Y₁
  have hi : Function.Injective (relabel (translate m z)) := («renaming» (translate m z)).injective
  rw [layer,layer,Register.anchor_shift z hy,fiber_shift,sum_image hi.injOn,
    _root_.sum_apply,_root_.sum_apply,map_sum]
  refine sum_congr rfl fun p _ => ?_
  have hc : price (relabel (translate m z) p).1 = price p.1 := carry_price _ _
  rw [_root_.smul_apply,_root_.smul_apply,map_smul,hc,contribution_slide g η hx hx' (z := z) rfl]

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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
