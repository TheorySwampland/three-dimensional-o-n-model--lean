module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Measure.Register

/-! Recover both the measured analytic pin and its exact frozen real transfers from a common registered array. -/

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
    {o : Acceleration.Euclidean.Program X₀.F r H δ η θ C}
    {hp : Acceleration.Cluster.Paid X₀.F η a m H ((X₀.F.ratio.val^(a+n))^(3-d)) q}
    {curve : ℝ → Table.Map X₀.F.Tone}

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000

open Turn.Draw.Local (Panel)
open Turn.Draw (choices Covers)
variable (F₀ : Panel X₀ z g o hp curve M P D) (c : Inputs o)
    (N₀ : ℕ)


open Final.Fair (SlotIndex Matches)
open Final.Frozen (View registered rowAt Measured Compatible)
open Final.Direct (Exact)
open Translation.Reversal (inserted)
open Translation.Reversal.Direct (domain domain_child)

open Translation.Reversal.Direct (unpriced unpriced_restores)
open Translation.Reversal.Direct.Proxy.Seed (marked Selected)
open Translation.Reversal.Normalize (Restores)
open Translation.Attach (starts)
open Translation.Packet (grid seedRegister)
open Reference Translation
variable {l : Filter ℝ} {W M₀ : Finset Site} {ε : ℝ}
    {B : Type} [MeasurableSpace B] {V : Tilt B}
    {J : Finset Site → ℝ → Finset SlotIndex → View X₀.F u r → ℝ}
local notation "Ξ" => domain m N₀
local notation "Y" => fun t => F₀.array (stop N₀) t (c,some (Ξ 1))

open Metric
open Final.Fair (degree payment)
open Final.Direct (Prefix)
open Translation.Reversal (Local)
open Translation.Reversal.Direct.Proxy.Seed (cluster residual)
variable {B₀ C₀ D₀ R₀ κ₄ : ℝ} {a₀ : ℕ}
local notation "Ω" => starts (grid V.zone g.geometry.positive.le) (seedRegister m M₀) V.zone
local notation "vals" => registerAt F₀ c N₀ J
local notation "tab" => initialTable F₀ c N₀ V M₀ l ε J

set_option maxHeartbeats 2000000 in
theorem measured_entry (hu : Ξ 1 = V.zone) (hε : 0 < ε)
    (hv : ∀ W ∈ Ω, ∀ V', Prefix m H Ξ N₀ (M₀ ∪ W) V' → ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G (ball 0 ε) ∧ (∀ᶠ t : ℝ in l, G t = vals W t V') ∧
      ∀ z ∈ ball (0:ℂ) ε, ‖G z‖ ≤ B₀ * (κ₄^W.card * (‖z‖^degree V' * payment C₀ D₀ V'))) :
    (∀ z ∈ ball (0:ℂ) ε, Local z V.zone tab) ∧
    (∀ X ⊆ V.zone, ∃ C : ℝ, ∀ᶠ t : ℝ in 𝓝[≠] 0, ‖tab t X‖ ≤ C * ‖t‖^X.card) ∧
    ∀ X ⊆ V.zone, ∀ᶠ t : ℝ in l, tab t X =
      (t:ℂ)^(cluster m V g.geometry.positive.le M₀ X).card *
        vals (cluster m V g.geometry.positive.le M₀ X) t
          (Final.Fair.append ∅ 0 (residual m V g.geometry.positive.le M₀ X)) := by
  have hs := Translation.Reversal.Direct.Proxy.Seed.select hv
  obtain ⟨hr,ho⟩ := hs.analytic hu hε (le_refl ε)
  exact ⟨hr,ho,fun _ hx => hs.initial_value hu hx⟩

set_option maxHeartbeats 2000000 in
theorem measured_start (hℓ : l ≤ 𝓝[≠] 0)
    (h₀ : curve 0 = X₀.base) (ha : AnalyticAt ℝ curve 0)
    (hu : Ξ 1 = V.zone) (hv : ∀ W ∈ Ω, ∀ V', Prefix m H Ξ N₀ (M₀ ∪ W) V' → ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G (ball 0 ε) ∧ (∀ᶠ t : ℝ in l, G t = vals W t V') ∧
      ∀ z ∈ ball (0:ℂ) ε, ‖G z‖ ≤ B₀ * (κ₄^W.card * (‖z‖^degree V' * payment C₀ D₀ V')))
    (hw : W ∈ Ω) (hm : ∀ᶠ t in l, Measured X₀.F u r m H Ξ (M₀ ∪ W) N₀ (J W t))
    (hc : ∀ᶠ t in l, Compatible g η (X₀.arc n (curve t)) Ξ (M₀ ∪ W) N₀ (J W t)) :
    (∀ᶠ t : ℝ in l, Restores V.zone t tab (unpriced tab t)) ∧
      ∀ᶠ t : ℝ in l, Exact m H Ξ t N₀ (M₀ ∪ W)
        (inserted (unpriced tab t) W) (vals W t) :=
  recorded F₀ c N₀ hℓ h₀ ha hu (Translation.Reversal.Direct.Proxy.Seed.select hv) hw hm hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Order
end
