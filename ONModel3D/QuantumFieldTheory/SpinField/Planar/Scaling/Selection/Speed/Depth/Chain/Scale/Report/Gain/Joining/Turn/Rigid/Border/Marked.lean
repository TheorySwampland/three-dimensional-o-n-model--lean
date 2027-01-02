module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Border.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Occurrence.Term

/-! Sum over the original node and level of each mark. Both tests use the report of that very node. -/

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
variable {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {o : F.Tables} {g : G.Tables} {d : ℕ} {η : Wide} {c t : ℝ}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    (e : Acceleration.Start.Local.Repricing F G c η o g x y)
    (s : F.Solvable ι T d o W) (v : ℝ → Fin d → ℝ)
    (h : Room.Ample G T K) (hs : Contact.Setup G T u)
open Address (atMark)
variable {e s v} {δ : ℝ}
    (A : Evidence e s v t)
    {w₀ : Fiber G u r X} {w₁ : Fiber G u r Y}
    {f : Table.Map (Site × Fiber G u r X)} {f' : Table.Map (Site × Fiber G u r Y)}
    (hn : (nodes w₀.val).image (Cube.item γ) = nodes w₁.val)
    (hJ : ∀ i ∈ nodes w₀.val, Covariant (turning γ) G u r X Y
      (net c a f (Address.report G u δ r X i))
      (net c a f' (Address.report G u δ r Y (Cube.item γ i))))

include h hs A hn hJ in
theorem marked_sum :
    (∑ m ∈ Room.markSet w₀.val, Seam.Actual.all e s v t (a,m,w₀.val)
      (net c a f (atMark δ m w₀))) =
    polarity γ.2 w₀.val * ∑ m ∈ Room.markSet w₁.val, Seam.Actual.all e s v t (a,m,w₁.val)
      (net c a f' (atMark δ m w₁)) := by
  have he : (nodes w₀.val).image (turning γ).item = nodes w₁.val := by rw [turned_item,hn]
  rw [Occurrence.sum_mark hs.fit w₀.property.1,Occurrence.sum_mark hs.fit w₁.property.1,
    ← hn,sum_image (Cube.injective γ).injOn,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hj : Cube.item γ i ∈ nodes w₁.val := hn ▸ mem_image_of_mem _ hi
  have hm := (turning γ).marks i
  rw [turned_item] at hm
  rw [hm,mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have H := marked w₀.property w₁.property he hi (mem_range.mp hk) a
  rw [turned_item] at H
  rw [atMark,atMark,Occurrence.slot_number hi,Occurrence.slot_number hj]
  exact actual_read h hs A H (hJ i hi)
    (Occurrence.reads a f A.cost _) (Occurrence.reads a f' A.cost _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Border
end
