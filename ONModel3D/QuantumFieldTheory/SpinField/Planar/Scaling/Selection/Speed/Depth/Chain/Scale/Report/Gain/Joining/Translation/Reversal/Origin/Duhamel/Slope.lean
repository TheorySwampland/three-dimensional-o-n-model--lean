module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Duhamel.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Allowance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Edge.Restricted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Edge.Natural
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Edge.Vacuum

/-! The degree-one term of the full error at real price is exactly a local exterior slope, even for a moving background and an arbitrary centering constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel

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


open Precision.Seed (Bare Mark)
open Joining.Translation.Reversal.Origin (reserved pin)
open Recovery.Letter (Word)
open Joining.Translation.Reversal.Direct.Stack (Symmetric)
variable (C₁ L₁ : ℝ)
    {ℓ : Filter ℝ} [ℓ.NeBot] (hS : Route.Trace.Component.Intrinsic.Sample e T 0 ℓ)
    {R N : ℕ}
    {A₀ J₀ : Type} [Fintype A₀] [NormedAddCommGroup J₀] [NormedSpace ℝ J₀]
    (L : Source G u r θ J₀) (d₀ : J₀)
    (J : Site → A₀ → J₀ →L[ℝ] Acceleration.Support.Space G (r/2) r {0})
    (U Y : Site → A₀ → Acceleration.Support.Space G (r/2) r {0})
    (p : Word A₀ R) (ha : η.val < a.val) (ha' : a.val < θ.val)
local notation "E₁" => Route.Trace.Component.Address.E A h hs hb hw δ MeasurableSet.univ
local notation "D₁" => reserved (E₁ (box N)) C₁ L₁
local notation "Z₁" => (fun w => cost (D₁) L d₀ J U Y w ha ha' hf hu g y)
set_option maxHeartbeats 1800000

include ha ha' in
theorem response_reserved :
    discrepancyTable hf hu g y (D₁) a =
      discrepancyTable hf hu g y (E₁ (box N)) a := by
  have hn := Route.Trace.Component.Address.E_natural A h hs hb hw δ MeasurableSet.univ (box N)
  have hn' := Joining.Translation.Reversal.Origin.reserved_natural _ C₁ L₁ hn
  refine Table.ext fun w => ?_
  rw [response_value _ _ _ _ _ hn' e.right e.second ha ha',
    response_value _ _ _ _ _ hn e.right e.second ha ha']
  rfl

include hS in
theorem pin_first (hR : box R ⊆ box N) (t c₀ : ℝ)
    (hi : ∀ i, ∑ y, Y i y = Acceleration.Support.point θ (unit G (r/2) r {0})) :
    (∑ w, Z₁ w t 1 * (Joining.Translation.Reversal.Origin.pin hR p w - c₀)) =
      t * Far.slope A h hs hb hw δ hf hu L Y p a ha' N := by
  have hn := Route.Trace.Component.Address.E_natural A h hs hb hw δ MeasurableSet.univ (box N)
  have hn' := Joining.Translation.Reversal.Origin.reserved_natural _ C₁ L₁ hn
  have he := address_response (X := box N) A h hs hb hw δ hf hu hS ha ha'
  have hz := physical_empty (X := box N) A h hs hb hw δ MeasurableSet.univ hf hu ha ha'
  rw [Far.slope_read A h hs hb hw δ hf hu L Y p ha' hR]
  rw [← response_reserved A h hs hb hw δ hf hu C₁ L₁ ha ha'] at he hz ⊢
  exact centered_first (D₁) L d₀ J U Y ha ha' hf hu g y hn' (RealArc.sample_analytic e)
    hi hz he hR p t c₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel
end
