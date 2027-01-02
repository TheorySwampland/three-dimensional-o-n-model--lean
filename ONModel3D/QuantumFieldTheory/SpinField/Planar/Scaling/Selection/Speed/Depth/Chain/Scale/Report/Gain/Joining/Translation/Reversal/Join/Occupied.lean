module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Join.Current
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Join.Ordinary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Join.Frozen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Pulse.Assembly
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Congruence

/-! On the measured vacuum the first derivative consists of the explicit moving letters and one physical insertion on their simultaneous frozen graph. Each site contributes its first arrival exactly once. -/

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
local notation "a₀" => Route.Body.initial ((Subtype fun x => x ∈ V)) z G u r X

set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 140000
open Route.Trace.Component
open Route.Trace.Component.Splice (MeasuredPins jointResponse)
open Translation.Reversal.Monomial (frozen)
variable {ℓ : Filter ℝ} [ℓ.NeBot] (hS : Intrinsic.Sample e T 0 ℓ)
    (hgap : G.protect*b ≤ Cell.margin r u v)
    (hu' : u ≤ 2*r/3) (hshort : ∀ w : Fiber G u r X, Splice.Short G r w.val)
    {T₀ : Table.Map (Fiber G u r X)}
    (hm : MeasuredPins β χ p H (fun i => U (p i) i 0) T₀)

include hf hS hgap hu' hshort hm in
set_option maxHeartbeats 2400000 in
theorem occupied (hV : V ⊆ X) (ha : η.val < a.val) (ha' : a.val < θ.val)
    (hβ : a.val ≤ β.val) (hβ' : β.val ≤ θ.val) :
    let d₀ := D₀
    let F₀ := fun i : ↥V => current d₀ f β ((Label.start z).add i (p i))
    N.eval _ (vacuum β a₀) (d₀.signal f β 1) =
      (∑ i : ↥V, N.eval _ (deriv (U (p i) i) 0)
        (cash hχ (passive_le hu hg) (front β θ empty i.val (F₀ i)))) +
      N.eval _ (frozen (fun i => U (p i) i 0))
        (jointResponse (A.bare h hs hb hw MeasurableSet.univ X) (ha.le.trans hβ)
          hβ' w₀ T₀ V v χ (hβ'.trans_lt hχ) 0) := by
  intro d₀ F₀
  have h₀ := ha.le.trans hβ
  have hj := Splice.frozen_response A h hs hb hw hS h₀ hχ hu hg hgap hβ' hV
    (empty_subset X) (w := w₀) (unit G u r ∅).property hu' hshort
    (disjoint_empty_left _) hm.symmetric 0 (fun i => U (p i) i 0)
  rw [assembly A h hs hb hw hχ hu hv hg gU hρ hp hR f p hf z hV ha ha' hβ hβ',hj]
  refine congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) ?_ ?_)
  · exact congrArg (Slot.price G β.val empty * ·)
      (Splice.ordinary_congr A h hs hb hw (V := V) h₀ hβ' 0 _ _
        (current_empty d₀ f p hf z hm h₀))
  refine sum_congr rfl fun i _ => ?_
  exact congrArg (N.eval _ (U (p i) i 0))
    (Band.responseTest_congr A h hs hb hw hχ hu hg h₀ (hV i.property) 0
      (current_first d₀ f p hf z hm h₀ i (hV i.property)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Pulse
end
