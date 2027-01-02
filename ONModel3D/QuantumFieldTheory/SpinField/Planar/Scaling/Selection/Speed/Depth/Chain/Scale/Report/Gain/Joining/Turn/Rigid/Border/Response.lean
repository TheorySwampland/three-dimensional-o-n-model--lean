module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Border.Marked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Polar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Count
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Volume

/-! The charge, drift, annulus, volume and marked response obey a single signed law at the same sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Border

open Finset Network Network.Flow
open Network.Flow.Mark.Tree (nodes)
open Network.Flow.Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3)
open Calibration.Symmetry
open Acceleration.Start
open Acceleration.Start.Transfer (Values)
open Acceleration.Support (Fiber)
open Shield.Frontier.Letter.Activation.Route.Trace.Component
open scoped Classical

set_option maxHeartbeats 1400000

variable {κ : Type} {F G : Frame κ} {T : Tuning κ}
    {X Y : Finset Site} {u r K : ℝ} {a : Wide}
    {γ : Group3} {W : Values}
open Transfer.RealArc (sampled shrink shell)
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
open Recovery.Letter.Restart.Symmetry (site)
variable {e s v} {δ b : ℝ}
    (A : Evidence e s v t)
    {w₀ : Fiber G u r X} {w₁ : Fiber G u r Y}
    {f : Table.Map (Site × Fiber G u r X)} {f' : Table.Map (Site × Fiber G u r Y)}
    (hn : (nodes w₀.val).image (Cube.item γ) = nodes w₁.val)
    (hJ : ∀ i ∈ nodes w₀.val, Covariant (turning γ) G u r X Y
      (net c a f (Address.report G u δ r X i))
      (net c a f' (Address.report G u δ r Y (Cube.item γ i))))

include h hs A hn hJ in
theorem actual_response (hb : Transfer.Bulk.Size G u r b) (he : X.image (site γ.1) = Y)
    (hJ' : ∀ i ∈ X, Covariant (turning γ) G u r X Y
      (net c a f i) (net c a f' (site γ.1 i))) :
    Address.response e s v b δ Set.univ t a w₀ (net c a f) =
      polarity γ.2 w₀.val * Address.response e s v b δ Set.univ t a w₁ (net c a f') := by
  have hW : Covariant (turning γ) G u r X Y W₀ W₀ := A.raw
  rw [Address.response,Address.response,mul_add]
  refine congrArg₂ (· + ·) ?_ (marked_sum h hs A hn hJ)
  rw [mul_add]
  refine congrArg₂ (· + ·) ?_ (volume_turn h hs hb w₀.property w₁.property L₀ C₀ D₀
    he hn hW hJ' A.columnLaw (A.pairs γ))
  rw [mul_add]
  refine congrArg₂ (· + ·) ?_ (halos_turn h hs L₀ Y₀ C₀ D₀ a hn hW hJ A.columnLaw (A.pairs γ))
  rw [mul_add]
  refine congrArg₂ (· + ·) (turn_contacts hs A.drive A.near hn hJ A.cost) ?_
  rw [turn_drift hs.fit hn hJ,mul_left_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Border
end
