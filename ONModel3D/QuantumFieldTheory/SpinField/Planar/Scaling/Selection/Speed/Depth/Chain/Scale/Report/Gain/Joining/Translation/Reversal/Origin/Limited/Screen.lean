module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Limited.Escape
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Duhamel.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Duhamel.Word

/-! A physical word splits exactly into the contribution from histories leaving the chosen set and a screened term at the same real price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel.Limited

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
    {η a θ : Wide} {r u c b : ℝ} {X V : Finset Site}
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

local notation "E₀" => Route.Trace.Component.Address.E A h hs hb hw δ MeasurableSet.univ V

open Precision.Seed (Bare Mark)
open Joining.Translation.Reversal.Origin (reserved)
open Residue (Expands)
variable (C₁ L₁ : ℝ)
local notation "D₀" => reserved (E₀) C₁ L₁
set_option maxHeartbeats 1500000
open Exterior.Response (responseError Majorant omitted)
open Route.Trace (enlarge measurable_enlarge)
variable (hX : X ⊆ V)
    {K₀ C₀ R₀ : ℝ} {f : ℕ → Flow.Family → Space → ℝ}
    (hk : 0 ≤ K₀) (hc₀ : 0 ≤ C₀)
    (hm : ∀ m, Majorant G u r X a c R₀ (K₀ * C₀^m) (f m))
    (he : ∀ m, Exterior.Response.omitted (e := e) (S := S) (v := v) (u := u) (r := r) (b := b) (a := a) m (f m))
    (ha : η.val < a.val) (ha' : a.val < θ.val) {n : ℕ}
local notation "edge₀" => K₀ * Far.mass * ((r*n/2)⁻¹)^3

variable {A₀ J₀ : Type} [Fintype A₀] [NormedAddCommGroup J₀] [NormedSpace ℝ J₀]
    (L : Source G u r θ J₀) (d₀ : J₀)
    (J : Site → A₀ → J₀ →L[ℝ] Acceleration.Support.Space G (r/2) r {0})
    (U Y : Site → A₀ → Acceleration.Support.Space G (r/2) r {0})
    (w : ↥V → A₀) {K₁ K₂ L₀ t Z : ℝ}

local notation "D₂" => tighten (marked (D₀)) ha ha'
local notation "B₃" => Joining.Precision.Seed.Bare.Rooted.ceiling θ (Stage.rate G T b r d C + M) C₁ L₁

local notation "Λ₀" => responseError A h hs hb hw δ hf hu V

def crossing (X : Finset Site) (t : ℝ) (m : ℕ) :=
  remainder (D₂) (escape X (Λ₀)) (labelledSource L d₀ J U Y t w) t m

omit [Fintype A₀] in
theorem screen (X : Finset Site) (t : ℝ) (m : ℕ) :
    cost (D₀) L d₀ J U Y w ha ha' hf hu g y t m -
      crossing A h hs hb hw δ hf hu C₁ L₁ ha ha' L d₀ J U Y w X t m =
      remainder (D₂) (screened X (Λ₀)) (labelledSource L d₀ J U Y t w) t m :=
  separated (D₂) (residual (marked (D₀)) (slice hf hu g y r V η)) (Λ₀) (signal A h hs hb hw δ hf hu C₁ L₁ ha ha'.le) (labelledSource L d₀ J U Y t w) t X m

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel.Limited
end
