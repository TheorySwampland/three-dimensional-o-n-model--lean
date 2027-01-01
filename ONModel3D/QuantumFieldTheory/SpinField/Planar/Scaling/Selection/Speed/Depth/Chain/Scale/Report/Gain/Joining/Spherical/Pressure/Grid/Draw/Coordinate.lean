module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Draw.Carry

/-! The registered output on a given parent support is the sum of the
real packet contributions at that support. This identity precedes evaluation. -/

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

set_option maxHeartbeats 570000
set_option synthInstance.maxHeartbeats 140000

namespace Terms

variable {w} (q : Terms w k p δ R Z H L C)

variable (m : Cost.Gauge (canvas (n*b) ha) (Common E) (Common E) k b p c D H)
    (he : x.Even m)

attribute [local irreducible] Geometry.source Cost.Stage.dispatch

variable {T : Type} [CommRing T]

section

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {g : Layer V} {l : Layer W}

private theorem result_default (u : Layer.Combine g l R C L) (f : u.J → T) (i : Finset l.X) :
    u.r.result f i = ∑ t ∈ u.factors, if t.biUnion u.r.site = i then ∏ j ∈ t, f j else 0 := by
  rw [Fusion.Registration.result,Fusion.merge,Translation.Vacuum.fold,Translation.Vacuum.fiber,sum_filter,
    Layer.Combine.factors,sum_filter]
  refine sum_congr rfl fun t _ => ?_
  by_cases h : (Fusion.lift (blocks u.proximity) u.r.label).Allowed t
  · simp only [Fusion.compatibleProduct,ite_eq_left h]
    exact congrArg (fun d => @ite T (t.biUnion u.r.site = i) d (∏ j ∈ t, f j) 0)
      (Subsingleton.elim _ _)
  simp only [Fusion.compatibleProduct,ite_eq_right h,ite_self]

theorem result_sum [d : DecidableEq l.X] (u : Layer.Combine g l R C L)
    (f : u.J → T) (i : Finset l.X) :
    u.r.result f i = ∑ t ∈ u.factors, if t.biUnion u.r.site = i then ∏ j ∈ t, f j else 0 := by
  have hd : d = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  subst d
  exact result_default u f i

end

variable [Algebra ℝ T] [CompleteSpace E] {v : Body (n*b) ha (Common E)}

theorem decode_coordinate (hv : ‖v‖ ≤ R+R) (f : Cluster (n*b) → T)
    (U : Finset (Cell n) → Common E →ₗ[ℝ] T)
    (h : ∀ t ∈ (q.paired x y a m he).factors, ∀ ht : (t : Finset (Cluster (n*b))).Nonempty,
      (∏ j ∈ t, f j) = U (t.biUnion (Draw.site a w.positive)) (q.packetAt x y a m he v t ht))
    {i : Finset (Cell n)} (hi : i ∈ active n A ha) :
    (q.paired x y a m he).r.result f i =
      U i (Record.coordinate i ((q.paired x y a m he).transfer v)) := by
  refine (result_sum (d := inferInstanceAs (DecidableEq (Cell n)))
    (q.paired x y a m he) f i).trans ?_
  rw [Layer.Combine.expand,map_sum,map_sum]
  refine sum_congr rfl fun t ht => ?_
  have hs : t ⊆ Draw.domain n b ha := ((q.paired x y a m he).nonempty ht).1
  have hn : t.Nonempty := ((q.paired x y a m he).nonempty ht).2
  erw [q.product_read x y a m he hv hn hs]
  let j := t.biUnion (Draw.site a w.positive)
  change (if j = i then ∏ k ∈ t, f k else 0) =
    U i ((canvas n ha).atSet ℝ (fun _ => Common E) i
      ((canvas n ha).inject ℝ (fun _ => Common E) j _))
  by_cases hj : j = i
  · rw [ite_eq_left hj,← hj]
    rw [Canvas.at_inject _ _ _ j (show j ∈ (canvas n ha).live from hj.symm ▸ hi)]
    exact h t ht hn
  rw [ite_eq_right hj,Canvas.at_other _ _ _ (Ne.symm hj),map_zero]

end Terms

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid
end
