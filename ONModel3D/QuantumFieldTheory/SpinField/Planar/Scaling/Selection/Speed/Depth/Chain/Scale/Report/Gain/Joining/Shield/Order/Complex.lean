module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Order.Register

/-! Use exactly the stopped panel for the complexified input at each slot of a frozen measurement. -/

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

open Metric
open Translation.Reversal (curveAt curve_regular slot slot_regular slot_real)
open Acceleration.Scalar (Hull embed)

def complexAt (e : Fin E₀.card ≃ ↥E₀) (t : ℂ) (i : Fin E₀.card) :
    Hull (Support.Space X₀.F u r (e i).val.2) :=
  slot X₀.F u r (q^2) (e i).val.2
    (curveAt F₀.branch (c,some W) (stop N) ((e i).val.1-1) t)

theorem complex_real (e : Fin E₀.card ≃ ↥E₀) {t : ℝ} (ht : (t:ℂ) ∈ ball (0:ℂ) F₀.disk) :
    complexAt F₀ c W N e t = fun i => embed _ (inputsAt F₀ c W N e t i) := by
  funext i
  rw [complexAt,curveAt,← (F₀.branch.curve.recover ht (stop N)).2,Scalar.extend_embed,
    slot_real]
  rfl

theorem complex_regular {ρ : ℝ} (hs : ρ < F₀.disk)
    (e : Fin E₀.card ≃ ↥E₀) (i : Fin E₀.card) (t : ℂ) (ht : t ∈ closedBall (0:ℂ) ρ) :
    AnalyticAt ℂ (fun s => complexAt F₀ c W N e s i) t :=
  slot_regular (curve_regular F₀.branch (c,some W) (stop N) _ hs t ht)

theorem complex_smooth {ρ : ℝ} (hs : ρ < F₀.disk)
    (e : Fin E₀.card ≃ ↥E₀) (i : Fin E₀.card) :
    DifferentiableOn ℂ (fun s => complexAt F₀ c W N e s i) (ball (0:ℂ) ρ) :=
  fun t ht => (complex_regular F₀ c W N hs e i t
    (ball_subset_closedBall ht)).differentiableAt.differentiableWithinAt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Order
end
