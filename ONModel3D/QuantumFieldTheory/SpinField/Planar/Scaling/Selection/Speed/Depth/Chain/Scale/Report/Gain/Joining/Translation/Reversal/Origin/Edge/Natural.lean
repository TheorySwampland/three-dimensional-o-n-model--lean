module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Edge.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Edge.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Merge.Double

/-! The sampled physical arc supplies permutation symmetry of the complete unlabelled input and its stationary derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Network Network.Flow Network.Flow.Room Finset MeasureTheory Filter
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Carrier Fiber unit)
open Acceleration.Start
open Acceleration.Start.Transfer
open Acceleration.Start.Transfer.RealArc (Stage Rates)
open Network.Volume (Space)
open Joining.Translation.Reversal.Origin (onChart)
open scoped Classical Topology

variable {κ : Type} {F G : Frame κ} {T : Tuning κ}
    {η a θ : Wide} {r u c b : ℝ} {X : Finset Site}
    {E : Set (Flow.Family × Space)}
    {o : F.Tables} {g : G.Tables}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    {e : Acceleration.Start.Local.Repricing F G c η o g x y}
    {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {d : ℕ} {W : Values} {S : F.Solvable ι T d o W}
    {v : ℝ → Fin d → ℝ}

local notation "V₀" => Acceleration.Start.Contact.raw F o η x

variable {K M : ℝ} {hK : 0 ≤ K} {hc : 1 ≤ c} {C : Rates}
    (A : Seam.Full e S hK hc v u r C M 0)
    (h : Ample G T K) (hs : Acceleration.Start.Contact.Setup G T u)
    (hb : Bulk.Size G u r b) (hw : η.val < θ.val) (δ : ℝ)
    (hE : MeasurableSet E)
    (hf : 1 ≤ G.protect) (hu : u ≤ 1)

local notation "E₀" => Route.Trace.Component.Address.E A h hs hb hw δ hE X
set_option maxHeartbeats 1500000

open Joining.Translation.Reversal.Direct.Stack (Symmetric)
variable {ℓ : Filter ℝ} [ℓ.NeBot]
    (hS : Route.Trace.Component.Intrinsic.Sample e T 0 ℓ)
local notation "U₀" => Route.Trace.Component.Address.E A h hs hb hw δ MeasurableSet.univ X

include hS in
omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ] [ℓ.NeBot] in
theorem chart_sample (ha : η.val ≤ a.val) (X : Finset Site) :
    ∀ᶠ t in ℓ, Symmetric a (onChart hf hu r X η a g y t) := by
  have he := (marked_scalar (r := r) (X := X) hf hu e ha).filter_mono
    (hS.punctured.trans nhdsWithin_le_nhds)
  filter_upwards [hS.eventually,he] with t ht hh w z hwz
  rw [hh w,hh z]
  rw [zero_add] at ht
  exact (hS.aligned.transfer (ht.reweight hS.fit c)).local w.val z.val w.property z.property hwz

include hS in
omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ] in
theorem chart_initial (ha : η.val ≤ a.val) (X : Finset Site) :
    Symmetric a (onChart hf hu r X η a g y 0) := by
  let f := onChart hf hu r X η a g y
  have h₀ : Tendsto f ℓ (𝓝 (f 0)) :=
    (onChart_analytic hf hu g y r X η a e.right e.second).continuousAt.tendsto.mono_left
      (hS.punctured.trans nhdsWithin_le_nhds)
  have hv (w : Fiber G u r X) : Tendsto (fun t => Slot.price G a.val w.val * f t w)
      ℓ (𝓝 (Slot.price G a.val w.val * f 0 w)) :=
    (((Table.eval w).continuous.tendsto _).comp h₀).const_mul _
  intro w z hwz
  exact tendsto_nhds_unique_of_eventuallyEq (hv w) (hv z)
    ((chart_sample hf hu hS ha X).mono fun _ ht => ht w z hwz)

include hS in
theorem address_symmetric (ha : η.val ≤ a.val) :
    respondsSymmetrically (U₀) a := by
  intro f hf' w z hwz
  have hP : Route.Trace.Component.Symmetric a
      (N.pre (Prod.snd : Site × Fiber G u r X → Fiber G u r X) measurable_snd f) := by
    intro i x x' hx hx' he
    rw [Route.Trace.Component.paid,dite_eq_left hx,Route.Trace.Component.paid,dite_eq_left hx',N.pre_apply,N.pre_apply]
    exact hf' ⟨x,hx⟩ ⟨x',hx'⟩ he
  exact Route.Trace.Component.Contribution.symmetric A h hs hb hw hS ha hP w z hwz 0

include hS in
theorem address_response (ha : η.val < a.val) (ha' : a.val < θ.val) :
    Symmetric a (discrepancyTable hf hu g y (U₀) a) :=
  response_symmetric hf hu g y (U₀) hS.punctured
    (Route.Trace.Component.Address.E_natural A h hs hb hw δ MeasurableSet.univ X)
    e.right e.second ha ha' (address_symmetric A h hs hb hw δ hS ha.le)
    (chart_initial hf hu hS ha.le X) (chart_sample hf hu hS ha.le X)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
