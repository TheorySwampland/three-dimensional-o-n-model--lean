module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Border.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Address.Reading

/-! Sum the translated seams over the original mark positions. The address of a retained chain is read at its actual old vertex. -/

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
variable (d₀ : Point 2)
    (hW : InOrder d₀ G u r X (Contact.raw F o η x t) (Contact.raw F o η x t))
local notation "R₀" => displacement d₀

open Address (report atMark)
variable {δ : ℝ} {J J' : Site → Values}
    {w₀ : Fiber G u r X} {w₁ : Fiber G u r Y}
    (hm : w₁.val = (displacement d₀).family w₀.val)
    (hJ : ∀ i ∈ nodes w₀.val, InOrder d₀ G u r X
      (J (Address.report G u δ r X i)) (J' (Address.report G u δ r Y ((displacement d₀).item i))))

include h hs hW hm hJ in
theorem shifted_seams (hf : Fit F) (hA : Intrinsic.Aligned F G)
    (h₁ : Turn.Integral.Seam.Sides s.motor W₀) (a : Wide) :
    (∑ m ∈ Room.markSet w₀.val,
      Seam.Actual.all e s v t (a,m,w₀.val) (J (atMark δ m w₀))) =
    ∑ m ∈ Room.markSet w₁.val,
      Seam.Actual.all e s v t (a,m,w₁.val) (J' (atMark δ m w₁)) := by
  have hw₁ : Carrier G u r Y ((R₀).family w₀.val) := hm ▸ w₁.property
  rw [hm,(R₀).mark_set]
  refine sum_congr rfl fun m hmem => ?_
  have hmark := Room.mem_markSet.mp hmem
  obtain ⟨i,hi⟩ := Room.slot_index hmark
  have hx : slot w₀.val m ∈ nodes w₀.val := mem_nodes.mpr ⟨i,hi.symm⟩
  have he : atMark δ m w₁ = Address.report G u δ r Y ((R₀).item (slot w₀.val m)) := by
    rw [atMark,hm,(R₀).slot_at (Room.mark_index hmark)]
  rw [he]
  exact shifted_all e s v h hs d₀ (p := (a,m,w₀.val)) w₀.property hmark hW
    (hJ _ hx) hw₁ hf hA h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Border
end
