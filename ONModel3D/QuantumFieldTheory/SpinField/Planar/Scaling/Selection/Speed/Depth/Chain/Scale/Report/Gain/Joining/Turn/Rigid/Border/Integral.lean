module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Border.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Measure

/-! Transport the opposite-volume insertion through the integral on the full space. Only the legal local values on the two matching domains are used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Border

open Finset Network Network.Flow
open Network.Flow.Mark.Tree (nodes mem_nodes nodes_join)
open Network.Flow.Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3)
open Scaling.Selection.Letter.Period.Magnetic.Recovery.Full (polarity_join)
open Calibration.Symmetry
open Acceleration.Start
open Acceleration.Start.Transfer (Pair Values)
open Acceleration.Start.Transfer.Shell (Root)
open Acceleration.Support (Carrier Fiber)
open Shield.Frontier.Letter.Activation.Route.Trace.Component
open scoped Classical

variable {κ : Type} {F G : Frame κ} {T : Tuning κ}
    {X Y : Finset Site} {u r K : ℝ} {a : Wide}
    {R : Rigid} {γ : Group3} {p p' : Root} {w z : Flow.Family}
    {i j : Pair G} {W V P : Values}
set_option maxHeartbeats 950000

open QFTInfra.Foundation (Point)
open MeasureTheory
open Seam.Opposite (density domain input)
open Passage (edge)
open Transfer (localValue)

variable (h : Room.Ample G T K) (hs : Contact.Setup G T u)
    (d : Transfer.Vector G) (D : Transfer.Dual G) (L : Table.Map ℕ)

include h hs in
theorem Match.integral (H : Match R G u r X Y p p')
    (hW : Covariant R G u r X Y W W) (hV : Covariant R G u r X Y V P)
    (hd : Turn.Column.uniform G d) (hD : Fixed G D R.turn)
    (he : transformed R.turn (pairNodes G i) = pairNodes G j) :
    Seam.Opposite.response G T i W V d D L p =
      polarity R.turn.2 p.2.2 * pairSign G R.turn i *
        Seam.Opposite.response G T j W P d D L p' := by
  have h₁ := hW.read _ _ (inside hs H.old H.left i) (inside hs H.new H.right j) (H.upper he)
  have h₂ : (∫ y : Point 2, density G T i (p,y) *
      localValue G T W V d D L (Seam.outer G i p) (edge G T (Seam.sphere G p) y)) =
      polarity R.turn.2 (Seam.outer G i p) *
        ∫ y : Point 2, density G T j (p',y) *
          localValue G T W P d D L (Seam.outer G j p') (edge G T (Seam.sphere G p') y) := by
    refine R.measured _ _ _ fun y => ?_
    by_cases hy : (p,y) ∈ Seam.Opposite.domain G T i
    · have hw' := input h hs H.old H.left hy
      have hz := input h hs H.new H.right ((H.domain hs.fit T he y).mp hy)
      rw [H.sphere] at hz
      have he' : edge G T (R.sphere (Seam.sphere G p)) (R.point y) =
          R.sphere (edge G T (Seam.sphere G p) y) := rfl
      rw [he'] at hz
      rw [H.weight hs.fit T he y,H.sphere,he',
        local_link hs hW hV (H.lower he) hd hD L hw' hz,mul_left_comm]
    rw [← H.weight hs.fit T he y,density,Set.indicator_of_notMem hy,zero_mul,zero_mul,mul_zero]
  rw [Seam.Opposite.response,Seam.Opposite.response,h₁,h₂,mul_mul_mul_comm,
    border_sign R.turn hs.fit H.old.1 H.left]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Border
end
