module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Spatial.Term
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.At
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Sum

/-! Relabel the entire weighted layer from a corresponding output site and pass to the convergent coefficient series. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn

open Network Network.Flow
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 site point_linear)
open Acceleration
open Calibration.Symmetry
open Support (Space Fiber Layout)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v r s : ℝ} {X Y X' Y' : Finset Site}
    {η θ : Wide} {g : Group3} {n m l : ℕ} {P : Fin n → Finset Site}
    {Q : Fin m → Finset Site} {e : Fin n ≃ Fin m}
open Finset
open Register (Packet Isolated Alone)
open Recovery.Letter.Restart.Symmetry (embed_site point_linear_apply)
open Stress.Fixed.Construction.Mesh.Root (embed)
variable {D E : Finset (Finset Site)} {H δ q : ℝ} {a : ℕ}
open Stress.Fixed.Construction.Mesh.Root
open Precision.Count (Connected)
open Recovery.Letter.Restart.Symmetry (site_add)

namespace Draw
variable {d k : ℕ} {ε : ℝ} {p : Marked}
variable (G : Acceleration.Cluster.Scheme F u r H δ m a)
    {x y : Bundle.Pair F u r} (hx : Corresponds η g q x y)

include hx

theorem paired_layer (hX : X.Nonempty) (d k : ℕ) :
    Paired η g (layer G η q X d k (fun _ => ((0:ℝ),x)))
      (layer G η q (rotate g X) d k (fun _ => ((0:ℝ),y))) := by
  obtain ⟨i,hi⟩ := hX
  have hj : site g.1 i ∈ rotate g X := mem_image_of_mem _ hi
  have he : Function.Injective (relabel (site g.1)) :=
    Function.LeftInverse.injective (relabel_cancel _)
  rw [layer_at G η q hi,layer_at G η q hj,
    fiber_image (site_index g m) (packet_iff g H) (connected_iff g H),
    sum_image he.injOn,_root_.sum_apply,_root_.sum_apply]
  refine paired_sum fun p _ => ?_
  rw [show (relabel (site g.1) p).1 = carry (site g.1) p.1 by rfl,carry_price]
  exact (paired_contribution G hx X d p).smul (price p.1)

theorem paired_coefficient (hp : Acceleration.Cluster.Paid F η a m H ε q)
    (hX : X.Nonempty) (d : ℕ) :
    Paired η g (coefficient G η q X d (fun _ => ((0:ℝ),x)))
      (coefficient G η q (rotate g X) d (fun _ => ((0:ℝ),y))) := by
  intro T U ht hu he
  have hl := (ContinuousMultilinearMap.hasSum_eval (converges G η hp X d).1.hasSum
    (fun _ => ((0:ℝ),x))).mapL T
  have hr := (ContinuousMultilinearMap.hasSum_eval (converges G η hp (rotate g X) d).1.hasSum
    (fun _ => ((0:ℝ),y))).mapL U
  exact hl.unique (hr.congr_fun fun k => paired_layer G hx hX d k T U ht hu he)

end Draw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn
end
