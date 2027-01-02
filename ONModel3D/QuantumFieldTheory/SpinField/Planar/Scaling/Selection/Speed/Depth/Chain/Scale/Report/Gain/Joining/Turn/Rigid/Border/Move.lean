module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Border.Addressed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.RawShift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Annuli
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Drift

/-! Translation of the entire physical response on the actual old and new cells. The shell and the volume terms use the same sampled matrix and column as the contact terms. -/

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
local notation "C₀" => Transfer.RealArc.column e s v t
local notation "D₀" => Transfer.RealArc.matrix e s t
local notation "L₀" => sampled (shrink s) η x t
local notation "Y₀" => sampled (shell s) η x t
set_option maxHeartbeats 1400000
open Acceleration
open Stress.Fixed.Construction.Mesh.Root (embed)
open Address (report atMark atPoint)
open Scaling.Selection.Letter.Period.Magnetic.Initial
variable {b δ : ℝ} {J J' : Site → Values} (hb : Transfer.Bulk.Size G u r b)
    {w₀ : Fiber G u r X} {w₁ : Fiber G u r Y} {z₀ : Site}
    (hz : Register.shift z₀ X = Y)
local notation "δ₀" => r • embed z₀
local notation "R₀" => displacement (δ₀)

variable (hm : w₁.val = (displacement (r • embed z₀)).family w₀.val)
    (hJ : ∀ i ∈ nodes w₀.val, InOrder (r • embed z₀) G u r X
      (J (Address.report G u δ r X i)) (J' (Address.report G u δ r Y ((displacement (r • embed z₀)).item i))))
    (hJ' : ∀ i ∈ X, InOrder (r • embed z₀) G u r X (J i) (J' (i + z₀)))

include h hs hb hz hm hJ hJ' in
theorem translated_response (hf : Fit F) (hA : Intrinsic.Aligned F G)
    (hi : Place.Invariant F W₀) (h₁ : Turn.Integral.Seam.Sides s.motor W₀)
    (a : Wide) :
    Address.response e s v b δ Set.univ t a w₀ J = Address.response e s v b δ Set.univ t a w₁ J' := by
  have hW : InOrder (δ₀) G u r X W₀ W₀ := raw_ordered hA hi _
  rw [Address.response,Address.response]
  refine congrArg₂ (· + ·) ?_ (shifted_seams e s v h hs (δ₀) hW hm hJ hf hA h₁ a)
  refine congrArg₂ (· + ·) ?_ ?_
  · refine congrArg₂ (· + ·) ?_ (halos_shift h hs L₀ Y₀ C₀ D₀ a hm hW hJ)
    refine congrArg₂ (· + ·) (sum_congr rfl fun i _ => ?_)
      (congrArg (_ * ·) (shift_drift (δ₀) hm hJ))
    exact shift_contact (δ₀) s.motor e.period e.long e.ends hs hm hJ W₀ (v t) i.1 i.2
  rw [hm]
  exact volume_shift h hs hb w₀.property L₀ C₀ D₀ hz hW hJ'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Border
end
