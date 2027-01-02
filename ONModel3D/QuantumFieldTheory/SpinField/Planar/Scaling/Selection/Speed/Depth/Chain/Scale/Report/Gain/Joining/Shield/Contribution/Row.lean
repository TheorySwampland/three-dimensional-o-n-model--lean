module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Address.Token
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Occurrence.Observe

/-! A single scalar series for every contribution at an old item. Keep the newly inserted volume separate from these terms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Contribution

open Network Network.Flow Network.Flow.Room MeasureTheory
open Acceleration.Start.Transfer
open Acceleration.Start.Transfer.RealArc (Stage Rates)
open Acceleration.Start
open Finset
open scoped NNReal Classical

variable {κ : Type} {F G : Frame κ} {T : Tuning κ} {a₀ θ : Wide}
    {r u K c : ℝ} {o : F.Tables} {g : G.Tables}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    {e : Acceleration.Start.Local.Repricing F G c a₀ o g x y}
    {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {d : ℕ} {W : Values} {s : F.Solvable ι T d o W}
    {hK : 0 ≤ K} {hc : 1 ≤ c} {v : ℝ → Fin d → ℝ}
    {b t : ℝ} {M : Rates} {m₁ : ℝ}

variable {I Z : Type} [Fintype I] [DecidableEq I] [Fintype Z]
    (A : Seam.Full e s hK hc v u r M m₁ t)
    (h : Ample G T K) (hs : Acceleration.Start.Contact.Setup G T u) (hb : Bulk.Size G u r b)
    (hw : a₀.val < θ.val)

variable {X V Y : Finset Site} {D : Set (Flow.Family × Network.Volume.Space)}
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Carrier)
open Precision.Seed (Bare Mark)
set_option maxHeartbeats 800000

open Filter
open Acceleration.Start.Local (region)
open Network.Flow.Mark.Tree (nodes)
open scoped Topology
variable {a : Wide} {ℓ : Filter ℝ} [ℓ.NeBot] {U : Finset Site}
  {P : Table.Map (Site × Fiber G u r X)} {Q : Table.Map (Site × Fiber G u r U)}
  {k δ : ℝ} {o' : Flow.Family} {D' : Set (Flow.Family × Network.Volume.Space)}
variable {i : Item} {w z : Flow.Family} {m l n : ℕ}
open Occurrence (position number)
open Address (report)
open Transfer.RealArc

variable {j : ℕ}

def chain (δ : ℝ) (a : Wide) (j : ℕ) (P : Table.Map (Site × Fiber G u r X))
    (w : Flow.Family) (n : ℕ) (i : Item) :=
  ∑ b : Contact.Key G d, Address.charge δ T a c b.1 b.2
    ((A.stage.contact.series b).z j) P w n i

def point (δ : ℝ) (a : Wide) (j : ℕ) (P : Table.Map (Site × Fiber G u r X))
    (w : Flow.Family) (i : Item) :=
  A.stage.drift.z j * Component.paid a P (Address.report G u δ r X i) w +
    Occurrence.term δ a P w i (position w i) (A.stage.shell.z j)

def static (δ : ℝ) (a : Wide) (j : ℕ) (P : Table.Map (Site × Fiber G u r X))
    (w : Flow.Family) (i : Item) :=
  (if i.marks = 0 then point A δ a j P w i else 0) +
    ∑ l ∈ range i.marks, Occurrence.term δ a P w i (number w i l) (A.expansion.z j)

def row (δ : ℝ) (a : Wide) (j : ℕ) (P : Table.Map (Site × Fiber G u r X))
    (w : Flow.Family) (n : ℕ) (i : Item) :=
  (if i.marks = 0 then chain A δ a j P w n i else 0) +
    if n = 0 then static A δ a j P w i else 0

def old (δ : ℝ) (a : Wide) (j : ℕ) (P : Table.Map (Site × Fiber G u r X))
    (w : Fiber G u r X) :=
  Component.value (Address.legs A h hs hw δ X) a j P w +
    Component.value (Address.seamRow A hw δ X) a j P w

theorem release (hD : MeasurableSet D) (δ : ℝ) (a : Wide) (j : ℕ)
    (P : Table.Map (Site × Fiber G u r X)) (w : Fiber G u r X) :
    Component.value (Address.E A h hs hb hw δ hD X) a j P w =
    old A h hs hw δ a j P w + Component.value (volumeRow A h hs hb hw hD X) a j P w := by
  simp only [Address.E,old,Component.value,Precision.Seed.Bare.add,map_add,
    _root_.add_apply,mul_add]
  exact add_right_comm ..

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Contribution
end
