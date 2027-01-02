module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Duhamel.Second
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Duhamel.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Duhamel.Uniform

/-! Reduce a physical pin at fixed nonzero price to its exterior slope and an explicit finite sum of intermediate orders. The discarded terms are uniformly small for the original positive centering. -/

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


open Shield.Frontier.Letter.Physical.TreeLaw.Stop (Course)
open Joining.Precision.Chart (valuation)
open Joining.Translation.Reversal.Origin (Displays)
open Precision.Seed.Bare.Rooted (ceiling reserve)
variable {K₁ K₂ L₀ t u₀ H δ₀ : ℝ} {m n : ℕ}
    (C₀ : Course G A₀ m n u₀ r H δ₀)
    (O : ContinuousMultilinearMap ℝ
      (fun _ : ↥(box N) => Acceleration.Support.Space G (r/2) r {0}) ℝ)

local notation "B₀" => Joining.Precision.Seed.Bare.Rooted.ceiling θ (Stage.rate G T b r d C + M) C₁ L₁
local notation "U₀" => (fun (i : (box N)) z =>
  Y i.val z + Precision.Seed.augmented J U Y t i.val z (t,d₀))
local notation "Z₂" => (fun w => cost (D₁) L d₀ J U Y w ha ha' hf hu g y t)
local notation "T₂" => slice hf hu g y r (box N) η
local notation "V₂" => markedChart hf hu g y r (box N) η


open UniqueCFT.Report (Law)
open Joining.Translation (Tilt Positive)
open Joining.Precision.Chart (represents exposed valuation_pos)
variable [Nonempty A₀] [MeasurableSpace A₀] [MeasurableSingletonClass A₀]
    {m₀ : ℕ} {P : Tilt (Word A₀ m₀)}
    (M₀ : Word A₀ m₀ → Law A₀)
    (q : ↥(box N) → Word A₀ m₀ → Acceleration.Support.Space G (r/2) r {0})
    {d₁ k : ℕ}

include hS in
set_option maxHeartbeats 2500000 in
theorem partial_sum (ho : Displays θ (onChart hf hu r (box N) η θ g y 0) O) (ht : t ≠ 0)
    (hr : Precision.Seed.Rows L J U Y K₁ K₂ t)
    (hL : Precision.Seed.allowance θ (K₁+K₂) ≤ L₁)
    (hv : ‖d₀‖ ≤ L₀ * ‖t‖) (hw₀ : Window hf hu g y r η a θ A₀ (B₀) L₀ d₁ t)
    (hQ : ∀ w : Word A₀ N, C₀.numerator (box N) w =
      Scaling.Selection.Letter.Period.Magnetic.N.eval _ (pressed (D₁) L d₀ J U Y t w ha ha') (V₂ a t))
    (hp : Positive P t)
    (hrep : represents O M₀ q (fun i => Joining.Precision.Chart.price P t i.val) (U₀))
    (hq : ∀ z : ↥(box N) → Word A₀ m₀, O (fun i => q i (z i)) = exposed P t (box N) z)
    (hC : C₀.source (box N) (fun _ => 1) ≠ 0)
    (hR : box R ⊆ box N) (hk : (box N).card ≤ d₁*(k+2)) :
    ‖Joining.Translation.Reversal.Origin.pinError C₀ O (U₀) R p * C₀.source (box N) (fun _ => 1) -
        t * Far.slope A h hs hb hw δ hf hu L Y p a ha' N -
        ∑ j ∈ range k, centered O (U₀) (Z₂) (Joining.Translation.Reversal.Origin.pin hR p) (j+2)‖ ≤
      ((1:ℝ)/2)^k := by
  obtain ⟨hsmall,hsum,Z,hz,hz',ht',hb'⟩ := hw₀
  have hh := second A h hs hb hw δ hf hu C₁ L₁ hS L d₀ J U Y p ha ha' C₀ O ho ht hr hL hv
    hsmall (hsum N).1 (hsum N).2 hQ (valuation_pos O M₀ q (U₀) hp hrep hq) hC hR
  have hn := Route.Trace.Component.Address.E_natural A h hs hb hw δ MeasurableSet.univ (box N)
  have hn' := Joining.Translation.Reversal.Origin.reserved_natural _ C₁ L₁ hn
  exact truncate (D₁) L d₀ J U Y ha ha' hf hu g y O (U₀) hn' ht hr
    (hL.trans (Joining.Precision.Seed.Bare.Rooted.reserve ..)) hv hz hz' (hb' N) ht' hk
    (indicator O M₀ q (U₀) hp hrep hq hR p) hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel
end
