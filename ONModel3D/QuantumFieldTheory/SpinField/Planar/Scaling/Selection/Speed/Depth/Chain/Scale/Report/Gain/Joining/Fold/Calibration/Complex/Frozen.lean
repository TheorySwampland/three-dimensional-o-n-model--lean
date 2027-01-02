module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Measure.Domain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frozen.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Boundary.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Order.Register

/-! Evaluate the actual frozen experiment at the registered panel slots on every sampled parameter. -/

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
variable {l : Filter ℝ} {W M₀ : Finset Site}
    {J : ℝ → Finset SlotIndex → View X₀.F u r → ℝ}
    {f₀ : ℝ → Finset Site → ℂ}
local notation "Ξ" => domain m N₀
local notation "Y" => fun t => F₀.array (stop N₀) t (c,some (Ξ 1))

theorem slots {L : Finset SlotIndex} (e : Fin L.card ≃ ↥L) (t : ℝ) :
    (fun i => rowAt q (Y t) (e i).val) = inputsAt F₀ c (Ξ 1) N₀ e t := rfl

set_option maxHeartbeats 1400000 in
theorem real_experiment (hℓ : l ≤ 𝓝[≠] 0) (h₀ : curve 0 = X₀.base) (ha : AnalyticAt ℝ curve 0)
    (hm : ∀ᶠ t : ℝ in l, Measured X₀.F u r m H Ξ (M₀ ∪ W) N₀ (J t))
    (hc : ∀ᶠ t : ℝ in l, Compatible g η (X₀.arc n (curve t)) Ξ (M₀ ∪ W) N₀ (J t))
    (hi : ∀ᶠ t : ℝ in l, Matches H Ξ (t:ℂ) (registered q (Y t) (J t)) 0 (M₀ ∪ W) ∅
      (inserted (f₀ t) W)) :
    ∀ᶠ t : ℝ in l, Exact m H Ξ (t:ℂ) N₀ (M₀ ∪ W) (inserted (f₀ t) W)
      (registered q (Y t) (J t)) := by
  filter_upwards [hm,hc,hi,(F₀.prefixes h₀ ha).filter_mono (hℓ.trans nhdsWithin_le_nhds)]
    with t hm hc hi hp'
  exact Final.Frozen.panel (hp' c (Ξ 1) N₀) (fun _ hj => domain_child hj) hm hc hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Order
end
