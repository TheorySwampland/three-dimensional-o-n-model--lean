module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Draw.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Spatial

/-! Use the pointwise choice of placement throughout the two-round transition,
including its complex norm estimates and its derivative at zero. -/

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

variable {w} (q : Terms w k p δ R Z H L C)

variable (m : Cost.Gauge (canvas (n*b) ha) (Common E) (Common E) k b p c D H)
    (he : x.Even m)

def offered (q : Terms w k p δ R Z H L C)
    (m : Cost.Gauge (canvas (n*b) ha) (Common E) (Common E) k b p c D H) (he : x.Even m) :=
  (x.axis m he).label (q.parameters x) (q.split x y a) le_rfl

def assigned (q : Terms w k p δ R Z H L C)
    (m : Cost.Gauge (canvas (n*b) ha) (Common E) (Common E) k b p c D H) (he : x.Even m)
    (v : Body (n*b) ha (Common E)) (j : Cluster (n*b)) :=
  (x.axis m he).value (q.split x y a) v j

theorem offered_read {v : Body (n*b) ha (Common E)} (hv : ‖v‖ ≤ R+R)
    {j : Cluster (n*b)} (hj : j ∈ Draw.domain n b ha) :
    (q.offered x y a m he).run j ((canvas (n*b) ha).extend (fun _ => Common E) v) =
      embed _ (extra b p D • q.assigned x y a m he v j) :=
  (x.axis m he).entry (q.parameters x) (q.split x y a) le_rfl hv hj

def collection (q : Terms w k p δ R Z H L C) :
    Word.Menu (g := x.layer) (h := y.layer) (canvas n ha) (q.account x y a)
      (fun _ => Hull (Common E)) (fun _ => Hull (Common E)) :=
  q.display.menu (s := q.account x y a) (g := x.layer) (h := y.layer) rfl (fun _ => rfl)
    (AlgEquiv.refl : MvPolynomial (Letters (n*b) (Common E)) ℂ ≃ₐ[ℂ] _)
    Function.Embedding.inr rfl (lower n ha _)

theorem collection_key (j : Cluster (n*b)) (v : Hull (Common E)) :
    (q.collection x y a).key j v = x.board.recorded j v := rfl

theorem paired_reach {r τ : ℝ} (ht : 0 ≤ τ) (hs : τ*A ≤ 1/8) (hr : 0 < r)
    (hn : 1 ≤ r*n) (z : Atlas.Space) :
    Distance.Reach (Draw.registration x y w a) (Spherical.Projection.rate (n*b) τ r z)
      (Spherical.Projection.rate n τ r z) (q.account x y a).l :=
  Distance.physical (Draw.labels a w.positive ha) w.width
    ((by decide : 3 ≤ 4).trans w.scale) w.threshold hr ht hs hn z

variable [CompleteSpace E]

def paired : Layer.Combine x.layer y.layer R C L :=
  (q.offered x y a m he).combine (q.collection x y a).decoder (tracking x w) q.packet

def paired_raw : (q.paired x y a m he).Raw :=
  (q.offered x y a m he).raw (q.collection x y a).decoder (tracking x w) q.packet

theorem paired_spare : Distance.Spare (q.paired x y a m he) :=
  (q.collection x y a).spare (q.offered x y a m he) (tracking x w) q.packet

theorem paired_zero (j) (hj : j ∈ (q.paired x y a m he).r.domain) :
    (q.paired x y a m he).label 0 j = 0 :=
  (q.collection x y a).zero (q.offered x y a m he) (tracking x w) q.packet j hj

theorem paired_spatial {r τ : ℝ} (ht : 0 ≤ τ) (hs : τ*A ≤ 1/8) (hr : 0 < r)
    (hn : 1 ≤ r*n) (z : Atlas.Space) {v : Body (n*b) ha (Common E)} (hv : ‖v‖ ≤ R)
    (u : Body (n*b) ha (Common E)) :
    let T := q.paired x y a m he
    ‖weight n ha (Common E) τ r z ((T.derivative v - T.derivative 0) u)‖ ≤
      Distance.price R (2*(2*Z)) * ‖v‖ * ‖weight (n*b) ha (Common E) τ r z u‖ :=
  Distance.derivative (q.offered x y a m he) (q.collection x y a).decoder
    (tracking x w) q.packet (q.paired_reach x y a ht hs hr hn z)
    (q.paired_spare x y a m he) (weighted_input x m he z) (q.weighted_output x y z) hv u

end Terms

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid
end
