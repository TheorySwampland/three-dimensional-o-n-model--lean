module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Order.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Direct.Route

/-! Apply the uniform order bound at every registration in the activated history, together with the surviving terminal supports. -/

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
    (W : Finset Site) (N : ℕ)

local notation "v₀" => (fun t => F₀.vector (stop N) t (c,some W))
local notation "Y" => (fun t => F₀.array (stop N) t (c,some W))

open Final.Fair (SlotIndex)
open Final.Direct (Delivered)
open Translation.Reversal (feeAt)
variable {E₀ : Finset SlotIndex}

def inputsAt (e : Fin E₀.card ≃ ↥E₀) (t : ℝ) (i : Fin E₀.card) :=
  Bundle.view X₀.F u r (q^2) (e i).val.2 (Y t ((e i).val.1-1))

theorem registered_price (h₀ : curve 0 = X₀.base) (ha : AnalyticAt ℝ curve 0)
    {ρ : ℝ} (hr : 0 < ρ) (hs : ρ < F₀.disk)
    {U : ℕ → Finset Site} {M₀ : Finset Site} {t : ℝ} (ht : ‖(t:ℂ)‖ ≤ ρ)
    (h : Delivered m H U N M₀ E₀)
    (e : Fin E₀.card ≃ ↥E₀) (i : Fin E₀.card) :
    (2:ℝ)^((e i).val.1+(e i).val.2.card) * ‖inputsAt F₀ c W N e t i‖ ≤
      ‖Translation.Packet.weight (feeAt (16*F₀.costBound) (2*((q^2)⁻¹/ρ)) (e i).val.1)
        t (e i).val.2‖ := by
  obtain ⟨hi,hx⟩ := h.complete _ (e i).property
  have hh := (h.valid _ (e i).property).1
  simpa only [inputsAt,Nat.sub_add_cancel hi] using real_price F₀ c W N h₀ ha hr hs
    ((e i).val.1-1) (by omega) hx.1 ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Order
end
