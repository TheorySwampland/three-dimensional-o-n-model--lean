module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Draw.Assignment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Piece

/-! The two equal charges in a direct fiber multiply the corresponding
isolated graph contributions, with no interaction between them. -/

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

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 140000

namespace Terms

attribute [local irreducible] Geometry.source Cost.Stage.dispatch

variable {w} (q : Terms w k p δ R Z H L C)

variable (m : Cost.Gauge (canvas (n*b) ha) (Common E) (Common E) k b p c D H)
    (he : x.Even m)

variable {i : Finset (Cell (n*b))} {j : Cluster (n*b)}

theorem offered_alone (hi : i ∈ active (n*b) A ha) (hj : Draw.payload j = {.inl i})
    (v : Body (n*b) ha (Common E)) :
    (q.offered x y a m he).run j ((canvas (n*b) ha).extend (fun _ => Common E) v) =
      embed _ (extra b p D • ((2:ℝ)⁻¹ • (Draw.stage w a (Draw.side j)).aloneOp i
        (centered m i (Record.coordinate i v)))) := by
  have ht : j ∈ (Draw.registration x y w a).domain :=
    Draw.member.mpr (by rw [hj]; exact lone hi)
  have hs : i ∈ x.layer.S := hi
  have hr := (x.axis m he).direct (q.parameters x) (q.split x y a) le_rfl v ht hs hj
  have hr' : (q.offered x y a m he).run j ((canvas (n*b) ha).extend (fun _ => Common E) v) =
      embed _ (extra b p D • q.assigned x y a m he v j) := hr
  have hd : admitted x.layer.G x.layer.S (Draw.payload j) := by
    rw [hj]
    exact Cost.Axis.accepted (g := x.layer) (i := i) hi
  rw [hr',q.assigned_live x y a m he v j hd,hj,direct,dite_eq_left (lone hi),
    Cost.Stage.dispatch_single]
  rfl

theorem chosen_value (hi : i ∈ active (n*b) A ha) (hj : Draw.payload j = {.inl i})
    (v : Body (n*b) ha (Common E)) :
    (q.offered x y a m he).value (q.collection x y a).decoder j v =
      embed _ ((2:ℝ)⁻¹ • operator (Draw.stage w a (Draw.side j)) m i
        (Record.coordinate i v)) := by
  let z := (Draw.stage w a (Draw.side j)).aloneOp i (centered m i (Record.coordinate i v))
  change (q.collection x y a).combine (Draw.site a w.positive j)
    ((q.collection x y a).key j
      ((q.offered x y a m he).run j ((canvas (n*b) ha).extend (fun _ => Common E) v))) = _
  rw [q.offered_alone x y a m he hi hj v]
  have hd := q.display.decode_one (s := q.account x y a) (g := x.layer) (h := y.layer)
    rfl (fun _ => rfl) (AlgEquiv.refl : MvPolynomial (Letters (n*b) (Common E)) ℂ ≃ₐ[ℂ] _)
    Function.Embedding.inr rfl (lower n ha _) j ((2:ℝ)⁻¹ • z)
  refine hd.trans ?_
  change embed _ (Spherical.Projection.Price.weight b p (4*k) (Draw.site a w.positive j).card •
    ((2:ℝ)⁻¹ • z)) = _
  rw [smul_comm,Draw.site,hj]
  rfl

variable [CompleteSpace E]

theorem chosen_piece (hi : i ∈ active (n*b) A ha) (hj : Draw.payload j = {.inl i})
    (v : Body (n*b) ha (Common E)) :
    (q.offered x y a m he).piece (q.collection x y a).decoder j v =
      (2:ℝ)⁻¹ • ((q.branch a (Draw.side j)).transition x y m he).single i v := by
  let z := (q.offered x y a m he).value (q.collection x y a).decoder j v
  change (lower n ha (Common E)).map
    ((canvas n ha).inject ℂ (fun _ => Hull (Common E)) (Draw.site a w.positive j) z) = _
  have h : z = embed _ ((2:ℝ)⁻¹ • operator (Draw.stage w a (Draw.side j)) m i
      (Record.coordinate i v)) := q.chosen_value x y a m he hi hj v
  rw [h,recover,Draw.site,hj,map_smul]
  exact congrArg ((2:ℝ)⁻¹ • ·) ((q.branch a (Draw.side j)).piece x y m he hi v).symm

theorem direct_average (hi : i ∈ active (n*b) A ha) (v : Body (n*b) ha (Common E)) :
    (q.paired x y a m he).single i v =
      (2:ℝ)⁻¹ • (((q.branch a false).transition x y m he).single i v +
        ((q.branch a true).transition x y m he).single i v) := by
  refine ((q.offered x y a m he).single_eq (q.collection x y a).decoder
    (tracking x w) q.packet i v).trans ?_
  let u : Cluster (n*b) := {.inl i}
  have hu : u ∈ source n b A ha := lone hi
  have hd : u ∉ ({Draw.stamp u} : Finset (Cluster (n*b))) :=
    notMem_singleton.mpr (Draw.different hu)
  have hf : Space.Label.index (g := x.layer) (h := y.layer) (Draw.registration x y w a) i =
      {u,Draw.stamp u} := Draw.options hu
  rw [hf,sum_insert hd,sum_singleton,q.chosen_piece x y a m he hi (Draw.plain hu) v,
    q.chosen_piece x y a m he hi (Draw.strip hu) v,Draw.plain_side hu,Draw.stamp_side,
    smul_add]

end Terms

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid
end
