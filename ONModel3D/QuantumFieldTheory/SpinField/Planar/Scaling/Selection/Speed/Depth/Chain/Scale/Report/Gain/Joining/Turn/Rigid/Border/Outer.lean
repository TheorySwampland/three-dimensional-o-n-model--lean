module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Border.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Link

/-! Every term of the physical outer seam has the same integral and endpoint series after displacement. No permutation invariance of the test is required. -/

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
open Transfer.RealArc (column sampled shrink shell)
variable {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {o : F.Tables} {g : G.Tables} {d : ℕ} {η : Wide} {c t : ℝ}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    (e : Acceleration.Start.Local.Repricing F G c η o g x y)
    (s : F.Solvable ι T d o W) (v : ℝ → Fin d → ℝ)
    (h : Room.Ample G T K) (hs : Contact.Setup G T u)
local notation "W₀" => Contact.raw F o η x t
local notation "C₀" => column e s v t
local notation "D₀" => Transfer.RealArc.matrix e s t
local notation "L₀" => sampled (shrink s) η x t
local notation "Y₀" => sampled (shell s) η x t
set_option maxHeartbeats 1400000
variable (d₀ : Point 2) (hw : Carrier G u r X p.2.2) (hm : IsMark p.2.2 p.2.1)
    (hW : InOrder d₀ G u r X (Contact.raw F o η x t) (Contact.raw F o η x t)) (hV : InOrder d₀ G u r X V P)
local notation "R₀" => displacement d₀

include h hs hw hm hW hV in
theorem shifted_outside (i : Pair G) :
    Seam.Actual.outside e s v i t p V =
      Seam.Actual.outside e s v i t (translated d₀ p) P := by
  rw [Seam.Actual.outside,Seam.Actual.outside,Seam.Actual.region,Seam.Actual.region,
    shifted_region d₀ hw hm h hs hW hV,Seam.Actual.unitTerm,Seam.Actual.unitTerm,
    Seam.Actual.fixed,Seam.Actual.fixed,shifted_scalar d₀ hw hm hs hW,
    shifted_test d₀ hw hm hs hV]
  refine congrArg₂ (· + ·) rfl (sum_congr rfl fun l _ => ?_)
  rw [Seam.Actual.halo,Seam.Actual.halo,shifted_scalar d₀ hw hm hs hW,
    shifted_halo d₀ hw hm h hs hW hV]
  exact congrArg₂ (· + ·) rfl (sum_congr rfl fun k _ => by
    rw [Seam.Actual.endpoint,Seam.Actual.endpoint,shifted_scalar d₀ hw hm hs hW,
      shifted_endpoint d₀ hw hm hs hV])

include h hs hw hm hW hV in
theorem shifted_all (hz : Carrier G u r Y ((R₀).family p.2.2))
    (hf : Fit F) (hA : Intrinsic.Aligned F G)
    (h₁ : Turn.Integral.Seam.Sides s.motor W₀) :
    Seam.Actual.all e s v t p V =
      Seam.Actual.all e s v t (translated d₀ p) P := by
  rw [Seam.Actual.all,Seam.Actual.all]
  refine sum_congr rfl fun i _ => ?_
  rw [Seam.Actual.term,Seam.Actual.term,
    shifted_outside e s v h hs d₀ hw hm hW hV,Seam.Actual.fixed,Seam.Actual.fixed,
    shifted_scalar d₀ hw hm hs hW,shifted_test d₀ hw hm hs hV]
  refine congrArg₂ (· + ·) (congrArg₂ (· * ·) rfl (congrArg₂ (· + ·) rfl ?_)) rfl
  exact sum_congr rfl fun j _ => by
    rw [Seam.Actual.inside,Seam.Actual.inside,shifted_side d₀ hw hm hz hf hA h₁,
      shifted_test d₀ hw hm hs hV]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Border
end
