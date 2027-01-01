module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Draw.Coherent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Draw.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost.Close

/-! Both rounds preserve the physical compatibility subspace. This is the carry
condition for the measured partition along the actual trajectory. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid

open Finset Atlas Pressure.Geometry
open Spherical.Projection (Canvas)
open Acceleration.Scalar (Hull embed)
open scoped Classical
open Reference Translation.Vacuum Network.Flow
open Spherical.Projection.Registration (Model)
open Spherical.Projection.Carrier
open Cost (Stage)

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A}
    {κ E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {F : Frame κ} {M : Model F}
    {c D B p δ R Z H L C : ℝ} {k : ℕ}
    (x : Record (n*b) ha (Common E)) (y : Record n ha (Common E))
    (w : Stage M E U n b ha c D B)
    (a : Bool → Anchor (n*b))

set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 140000

namespace Terms

variable {w} (q : Terms w k p δ R Z H L C)

variable (m : Cost.Gauge (canvas (n*b) ha) (Common E) (Common E) k b p c D H)
    (he : x.Even m)

def packetAt (q : Terms w k p δ R Z H L C)
    (m : Cost.Gauge (canvas (n*b) ha) (Common E) (Common E) k b p c D H) (he : x.Even m)
    (v : Body (n*b) ha (Common E)) (t : Finset (Cluster (n*b))) (ht : t.Nonempty) :=
  q.display.costed (Draw.site a w.positive) t ht (fun j => q.assigned x y a m he v j.val)

variable [CompleteSpace E] {t : Finset (Cluster (n*b))}
    {v : Body (n*b) ha (Common E)}

theorem product_read (hv : ‖v‖ ≤ R+R) (ht : t.Nonempty) (hs : t ⊆ Draw.domain n b ha) :
    (q.paired x y a m he).product t v =
      put ha (t.biUnion (Draw.site a w.positive)) (q.packetAt x y a m he v t ht) := by
  let z := q.assigned x y a m he v
  have hr := q.display.real (Draw.site a w.positive) t ht (fun j => z j.val)
  refine ((q.offered x y a m he).decode_product (q.collection x y a)
    (tracking x w) q.packet v t (fun j => embed _ (extra b p D • z j))
    (fun j hj => q.offered_read x y a m he hv (hs hj))
    (embed _ (q.packetAt x y a m he v t ht)) hr).trans ?_
  let d := fun i j : Cell n => Classical.propDecidable (i = j)
  let s := @Finset.biUnion _ _ d t (Draw.site a w.positive)
  refine (recover ha s (q.packetAt x y a m he v t ht)).trans ?_
  exact congrArg (fun e => put ha (@Finset.biUnion _ _ e t (Draw.site a w.positive))
    (q.packetAt x y a m he v t ht)) (Subsingleton.elim d _)

theorem carry (U₁ : Finset (Cell (n*b)) → Submodule ℝ (Common E))
    (U₀ : Finset (Cell n) → Submodule ℝ (Common E))
    (hpack : w.Packets U₀)
    (hpoint : ∀ i : Cell (n*b), ∀ z ∈ U₁ {i},
      w.point i (centered m {i} z) ∈ U₀ {Cell.parent w.positive i})
    (v : Body (n*b) ha (Common E)) (hi : v ∈ supported ha U₁) (hv : ‖v‖ ≤ R+R) :
    (q.paired x y a m he).transfer v ∈ supported ha U₀ := by
  rw [Layer.Combine.expand]
  refine Submodule.sum_mem _ fun t ht => ?_
  have hs : t ⊆ Draw.domain n b ha := ((q.paired x y a m he).nonempty ht).1
  have hn : t.Nonempty := ((q.paired x y a m he).nonempty ht).2
  refine (q.product_read x y a m he hv hn hs).symm ▸ put_supported ha U₀ ?_
  have hp := q.display.costed_mem M k (Draw.site a w.positive) t U₀ hpack hn
    (fun j => q.assigned x y a m he v j.val)
    (fun j => q.assigned_mem x y a m he U₁ U₀ hpack hpoint hi (hs j.property))
  refine (congrArg (fun s => q.packetAt x y a m he v t hn ∈ U₀ s) ?_).mp hp
  exact congrArg (fun d => @Finset.biUnion _ _ d t (Draw.site a w.positive))
    (Subsingleton.elim _ _)

end Terms

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid
end
