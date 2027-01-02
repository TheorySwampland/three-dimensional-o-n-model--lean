module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Order.Weights
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Complex.Prefix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Measure.Register
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Analytic.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Taylor

/-! At every legal prefix the real panel values are the restrictions of the same disk functions. Their prices use the complete slot list. -/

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
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 2000000

open Turn.Draw.Local (Panel)
variable (F₀ : Panel X₀ z g o hp curve M P D) (c : Inputs o) (N₀ : ℕ)
    {ρ s₁ : ℝ} {W S : Finset Site}

open Final.Fair (SlotIndex)
open Final.Direct (Delivered Prefix)
open Translation.Reversal.Direct (domain)
open Translation.Reversal (feeAt)
open Metric
open Real (exp)
open Acceleration.Scalar (Hull embed)
open Acceleration.Support (Space Fiber)
open Scaling.Selection.Letter.Period.Magnetic (N)

variable {L : Finset SlotIndex} (e : Fin L.card ≃ ↥L)
    (h₀ : curve 0 = X₀.base) (ha : AnalyticAt ℝ curve 0)
    (hρ : 0 < ρ) (hρ' : ρ < F₀.disk) (hs : 0 < s₁) (hs' : s₁ ≤ ρ)
    (hL : Prefix m H (domain m N₀) N₀ (S ∪ W) L)

local notation "U₀" => domain m N₀
local notation "V₀" => inputsAt F₀ c (U₀ 1) N₀ e
local notation "V₁" => complexAt F₀ c (U₀ 1) N₀ e
local notation "P₁" => 16*F₀.costBound
local notation "Q₁" => 2*((q^2)⁻¹/ρ)

include hρ hρ' in
theorem complex_agrees :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, V₁ t = fun i => embed _ (V₀ t i) := by
  have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[≠] 0) (𝓝 (0:ℂ)) := by
    simpa using (Complex.continuous_ofReal.tendsto (0:ℝ)).mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ))
  filter_upwards [ht.eventually (ball_mem_nhds _ (hρ.trans hρ'))] with t ht'
  exact complex_real F₀ c (U₀ 1) N₀ e ht'

include hρ' hs' in
theorem complex_extension (i : Fin L.card) :
    AnalyticOnNhd ℂ (fun z => V₁ z i) (ball 0 s₁) :=
  fun z hz => complex_regular F₀ c (U₀ 1) N₀ hρ' e i z
    (ball_subset_closedBall (ball_subset_ball hs' hz))

include h₀ ha hρ hρ' hs' hL in
theorem complex_charge (z : ℂ) (hz : z ∈ ball 0 s₁) (i : Fin L.card) :
    (2:ℝ)^((e i).val.1+(e i).val.2.card) * ‖V₁ z i‖ ≤
      ‖Translation.Packet.weight (feeAt (P₁) (Q₁) (e i).val.1) z (e i).val.2‖ :=
  complex_price F₀ c (U₀ 1) N₀ h₀ ha hρ hρ' hL.valid hL.complete e z (ball_subset_ball hs' hz) i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Order
end
