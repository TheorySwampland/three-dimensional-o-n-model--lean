module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Pulse.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Band.Program
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.First

/-! Use the charged first-hit identity at every prescribed site with the real current for the observed word. Separate explicit letter derivatives from insertion responses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Pulse

open Network Network.Flow Network.Flow.Room Finset MeasureTheory Filter
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Carrier Fiber unit)
open Acceleration.Start
open Acceleration.Start.Transfer (Values)
open Acceleration.Support (Space)
open Translation.Reversal.Monomial (Responses stamped place)
open Route
open Route.Band (Motion stepGerm letters rate cash passive_le front responseTest)
open Scaling.Selection.Letter.Period.Magnetic.Placement (empty price_empty)
open scoped Classical Topology NNReal

variable {κ : Type} {F G : Frame κ} {T : Tuning κ}
    {η a θ χ β : Wide} {r u c b : ℝ}

open Acceleration.Start.Transfer.RealArc (Stage column matrix sampled)
open Acceleration.Start.Transfer

variable {o : F.Tables} {g : G.Tables}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    {e : Acceleration.Start.Local.Repricing F G c η o g x y}
    {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {d : ℕ} {W : Values} {S : F.Solvable ι T d o W}
    {vel : ℝ → Fin d → ℝ} {v : ℝ}

variable {K m : ℝ} {hK : 0 ≤ K} {hc : 1 ≤ c} {M : RealArc.Rates}
    (A : Seam.Full e S hK hc vel u r M m 0)
    (h : Ample G T K) (hs : Acceleration.Start.Contact.Setup G T u)
    (hb : Bulk.Size G u r b) (hw : η.val < θ.val) (hχ : θ.val < χ.val)
    (hu : r/2 ≤ u) (hv : 0 ≤ v) (hg : u+v < r) {P Q : ℝ} {ρ : ℝ≥0}
    {X V : Finset Site} {Z : Type} [Fintype Z]
    {U : Z → ∀ i : ↥V, ℝ → Space G v r {i.val}}
    (gU : ∀ z i, Motion P Q (U z i))
    (hρ : ∀ z i, (stepGerm A h hs hb hw hχ hu hv hg (gU z i)).Room ρ)
    (hp : 0 < ρ) (hR : 1 ≤ rate G T b r u v d M m θ χ P Q)
    (f : Table.Map (Label.State (↥V) Z G u r X))
    {H : Responses G u r X V Z} (p : ↥V → Z)
    (hf : ∀ w, Slot.price G η.val w.2.val * f w = stamped p H w)
    (z : Z)

local notation "J₀" => fun z => Route.Band.letters A h hs hb hw hχ hu hv hg (gU z) (hρ z)
local notation "D₀" => Band.Trace.body A h hs hb hw (Cell.choose r V) J₀ hR hp X
local notation "w₀" => unit G u r X
local notation "a₀" => Route.Body.initial (Subtype fun i => i ∈ V) z G u r X

set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 140000

include hf in
theorem assembly (hV : V ⊆ X) (ha : η.val < a.val) (ha' : a.val < θ.val)
    (hβ : a.val ≤ β.val) (hβ' : β.val ≤ θ.val) :
    let d₀ := D₀
    let F₀ := fun i : ↥V => current d₀ f β ((Label.start z).add i (p i))
    N.eval _ (vacuum β a₀) (d₀.signal f β 1) =
      (∑ i : ↥V, N.eval _ (deriv (U (p i) i) 0)
        (cash hχ (passive_le hu hg) (front β θ empty i.val (F₀ i)))) +
      (Slot.price G β.val empty * N.eval _ ((d₀.ordinary ∅).run β 0 w₀)
        (current d₀ f β (Label.start z)) +
       ∑ i : ↥V, N.eval _ (U (p i) i 0)
         (responseTest A h hs hb hw hχ hu hg β i.val w₀ (F₀ i) 0)) := by
  intro d₀ F₀
  rw [signal d₀ f p hf z ha ha' hβ hβ',add_left_comm _ (Slot.price G β.val empty * _),
    ← sum_add_distrib]
  refine congrArg (_ + ·) (sum_congr rfl fun i _ => ?_)
  change Slot.price G β.val empty * N.eval _ (N.reindex Prod.snd measurable_snd
    ((Band.issue (Cell.choose r V) (J₀ (p i)) hb hp hw hR ∅ i).run β 0 w₀)) _ = _
  rw [N.eval_reindex]
  exact Band.first A h hs hb hw hχ hu hv hg (gU (p i)) (hρ (p i)) hp hR
    ∅ i (notMem_empty _) (ha.le.trans hβ) w₀ (hV i.property)
    (notMem_empty _) (unit G u r ∅).property (F₀ i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Pulse
end
