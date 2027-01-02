module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Border.Margin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Border.Pairing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Halo
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Measure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Response

/-! Displace the full outer contribution, including its opposite-volume integral and the ordered responses at all physical endpoints. -/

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
open QFTInfra.Foundation (Point radius)
variable (d₀ : Point 2) (hw : Carrier G u r X p.2.2) (hm : IsMark p.2.2 p.2.1)
local notation "R₀" => displacement d₀
open MeasureTheory
open Seam.Tip (Leg location pointer)
variable (h : Room.Ample G T K) (hs : Contact.Setup G T u)
    (hW : InOrder d₀ G u r X W W) (hV : InOrder d₀ G u r X V P)

include hs hw hm hW in
theorem shifted_scalar (i : Pair G) :
    W (Seam.inner G i p) = W (Seam.inner G i (translated d₀ p)) := by
  rw [translated_inner d₀ hm]
  exact hW _ (inside hs hw hm i)

include hs hw hm hV in
theorem shifted_test (i : Pair G) :
    V (Seam.outer G i p) = P (Seam.outer G i (translated d₀ p)) := by
  rw [translated_outer d₀ hm]
  exact hV _ (outside hs hw hm i)

include h hs hw hm hW hV in
theorem shifted_region (i : Pair G) (d : Transfer.Vector G) (D : Transfer.Dual G)
    (L : Table.Map ℕ) :
    Seam.Opposite.response G T i W V d D L p =
      Seam.Opposite.response G T i W P d D L (translated d₀ p) := by
  rw [Seam.Opposite.response,Seam.Opposite.response,shifted_scalar d₀ hw hm hs hW]
  refine congrArg₂ (· * ·) rfl ?_
  refine Eq.trans ?_ ((R₀).transform_volume _)
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  rw [translated_density d₀ hm]
  by_cases hy : (p,y) ∈ Seam.Opposite.domain G T i
  · have ht := Seam.Opposite.input (p := p) h hs hw hm hy
    rw [translated_outer d₀ hm,translated_sphere d₀ hm]
    exact congrArg (_ * ·) (local_ordered hs hW hV d D L ht)
  rw [Seam.Opposite.density,Set.indicator_of_notMem hy,zero_mul,zero_mul]

include h hs hw hm hW hV in
theorem shifted_halo (i : Pair G) (l : Leg G i) (d : Transfer.Vector G) (D : Transfer.Dual G)
    (L g : Table.Map ℕ) :
    Transfer.Shell.raw G T W V d D L g (location i l p) =
      Transfer.Shell.raw G T W P d D L g (location i l (translated d₀ p)) := by
  rw [translated_tip d₀ hm]
  exact halo_shift h hs (outside hs hw hm i) (Seam.Tip.point i l p) L g d D p.1 hW hV

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Border
end
