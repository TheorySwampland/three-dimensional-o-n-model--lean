module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Complex.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Complex.Prefix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Order.Weights

/-! Charge every displayed exterior branch at its actual panel slots, with a common radius and the original real readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Order

open Filter Acceleration
open Acceleration.Euclidean (Program Inputs seed source allowance)
open scoped Topology Classical ENNReal NNReal
open Network Network.Flow
open Network.Eliminate (low)
open Calibration.High (Supply)
open Precision.Count (Connected)
open Acceleration.Menu (Column Signal)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u r H δ q C T σ P D : ℝ}
    [FiniteDimensional ℝ (low Q Δ p)] {η θ : Wide}
    {M a m n j i b k : ℕ} {A : Type} [Fintype A]
    {X₀ : Supply κ Q Δ p d u η}
    {s : Signal A X₀.F u Δ σ} {h : Slot.Room X₀.F u θ (X₀.F.ratio.val^3)}
    {hw : η.val ≤ θ.val}
    {z : Column X₀ s h hw r m j i b k C T}
    {g : Acceleration.Cluster.Scheme X₀.F u r H δ m a}
    {o : Program X₀.F r H δ η θ C}
    {hp : Acceleration.Cluster.Paid X₀.F η a m H ((X₀.F.ratio.val^(a+n))^(3-d)) q}
    {curve : ℝ → Table.Map X₀.F.Tone}

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000

open Turn.Draw.Local (Panel)
open Turn.Draw (choices Covers)
variable (F₀ : Panel X₀ z g o hp curve M P D) (c : Inputs o)
    (W₀ : Finset Site) (N₀ : ℕ)


open Finset Filter Metric MeasureTheory
open Final.Fair (SlotIndex degree volume payment)
open Final.Direct (Prefix)
open Frontier.Letter
open Frontier.Letter.Activation (Record grade)
open Frontier.Letter.Activation.Record (charge divided)
open Acceleration.Support (Fiber tensor)
open Scaling.Selection.Letter.Period.Magnetic (N)
open UniqueCFT.Report (Law)
open Real (exp)
open Translation.Packet (price)

variable {δ₁ B s₁ K₀ ρ ρ₀ : ℝ} {W X M₀ : Finset Site}
    {L : Finset SlotIndex} {U : ℕ → Finset Site}
    {κ₁ V₁ U₀ : Type} [MeasurableSpace V₁] [MeasurableSpace U₀] {F₁ : Frame κ₁}
    {η₁ θ₁ : Wide} {n₀ : ℕ} {k₀ : ℝ}
    {D₁ : Activation.Record F₁ V₁ η₁ θ₁ k₀ X} {T₀ : Activation.Record.Reading V₁}
    {Ω I Z₀ : Type} [MeasurableSpace Ω] [Fintype I] [Fintype Z₀] [DecidableEq I]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Q₁ : Ω → I → Law Z₀}
    {q₁ : Law (I → Z₀)} {c₁ : ℝ} {g₁ : (I → Z₀) → ℝ}
    {used : U₀ → ℕ} {x : ℕ → N U₀} {y : ℝ → ℂ}

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 6144 in
theorem measured_terminal {l : Filter ℝ} (hℓ : l ≤ 𝓝[≠] 0)
    (h₀ : curve 0 = X₀.base) (ha : AnalyticAt ℝ curve 0)
    (hs : 0 < s₁) (hs' : s₁ ≤ ρ₀) (hr₀ : ρ₀ < F₀.disk)
    (hl : Prefix m H U N₀ M₀ L) (e : Fin L.card ≃ ↥L)
    (a₀ : ∀ i, Fiber X₀.F u r (e i).val.2)
    {ψ : U₀ × (∀ i, Fiber X₀.F u r (e i).val.2) → V₁}
    {β : U₀ × (∀ i, Fiber X₀.F u r (e i).val.2) → ℝ}
    (hψ : Measurable ψ) (hβ : Measurable β) (h₁ : ∀ z, |β z| ≤ 1)
    (hD : D₁.Decoupled T₀ c₁ μ Q₁ g₁) (hq : Base μ Q₁ q₁ δ₁)
    (hg : ∀ i, g₁ i ∈ Set.Icc 0 1)
    {d₁ : ℕ} (hn : X.card ≤ n₀ + d₁*(W.card + volume L))
    (hr : exp (4*charge k₀ δ₁ η₁ θ₁*s₁*d₁) ≤ 2)
    (hc : exp (2*charge k₀ δ₁ η₁ θ₁*s₁) ≤ 3/2)
    (hu : ∀ z, β z ≠ 0 → D₁.used (ψ z) ≤ used z.1)
    (hx : ∀ j, x j ∈ grade used j)
    (hC : 0 ≤ K₀) (hx' : ∀ j, ‖x j‖ ≤ exp θ₁.val*K₀^j)
    (hd : δ₁⁻¹*K₀*s₁ ≤ 1/2) (hρ : 2*(δ₁⁻¹*K₀) ≤ ρ)
    {a₁ k₁ : ℕ} (hB : 2*charge k₀ δ₁ η₁ θ₁*k₁ ≤ B) (hk : n₀ ≤ k₁*(a₁+1))
    (hy : ∀ᶠ t : ℝ in l,
      y t = divided T₀ θ₁ (fun j => N.push ψ β hψ hβ zero_le_one h₁
        (N.product (x j) (tensor a₀ (inputsAt F₀ c W₀ N₀ e t)))) W.card t) :
    ∃ J : ℂ → ℂ, DifferentiableOn ℂ J (ball 0 s₁) ∧
      (∀ᶠ t : ℝ in l, J t = y t) ∧
      ∀ z ∈ ball (0:ℂ) s₁, ‖J z‖ ≤ 16*exp θ₁.val * Translation.Packet.price B s₁ a₁ *
        (ρ^W.card * (‖z‖^degree L * payment (16*F₀.costBound) (2*((q^2)⁻¹/ρ₀)) L)) := by
  have hρ₀ := hs.trans_le hs'
  refine Final.Fair.paid_terminal a₀ hψ hβ h₁ hD hq hg hn hs hr hc hu hx hC hx' hd hρ
    hl.complete e (complexAt F₀ c W₀ N₀ e) ?_ ?_ hB hk
    (u := inputsAt F₀ c W₀ N₀ e) ?_ hy
  · exact fun i z hz => complex_regular F₀ c W₀ N₀ hr₀ e i z
      (ball_subset_closedBall (ball_subset_ball hs' hz))
  · exact fun z hz => complex_price F₀ c W₀ N₀ h₀ ha hρ₀ hr₀ hl.valid hl.complete e z
      (ball_subset_ball hs' hz)
  have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto (0:ℝ)).mono_left
        (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
  exact ((ht.eventually (ball_mem_nhds _ (hρ₀.trans hr₀))).filter_mono hℓ).mono fun _ hz =>
    complex_real F₀ c W₀ N₀ e hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Order
end
