module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Order.Prefix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Order.Reserve
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Each stopped trajectory pays the same activity price on every nonempty support at every observed level. -/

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

open Metric
open Translation.Reversal (feeAt curveAt curve_regular curve_real slot slot_real)
variable {X : Finset Site}

theorem actual (h₀ : curve 0 = X₀.base) (ha : AnalyticAt ℝ curve 0)
    {ρ : ℝ} (hr : 0 < ρ) (hs : ρ < F₀.disk) (j : ℕ) (hj : j ≤ N)
    (hx : X.Nonempty) {t : ℂ} (ht : ‖t‖ ≤ ρ) :
    (2:ℝ)^(j+1+X.card) *
        ‖slot X₀.F u r (q^2) X (curveAt F₀.branch (c,some W) (stop N) j t)‖ ≤
      ‖Translation.Packet.weight (feeAt (16*F₀.costBound) (2*((q^2)⁻¹/ρ)) (j+1)) t X‖ := by
  have hq := sq_pos_of_pos (one_pos.trans_le hp.one)
  have hC := F₀.cost_pos
  have hp' := slot_price hq hr (show 0 < F₀.costBound*(1/2)^j by positivity) hx
    (prefix_order F₀ c W N h₀ ha j hj X) (curve_regular F₀.branch (c,some W) (stop N) j hs)
    (curve_real F₀.branch (c,some W) (stop N) j)
    (curve_margin F₀.branch (c,some W) (stop N) j hs) ht
  rw [extra hx hC (show 0 < (q^2)⁻¹/ρ by positivity),
    show j+1+X.card = j+X.card+1 by omega,pow_succ,mul_assoc]
  exact mul_le_mul_of_nonneg_left hp' (by positivity)

theorem real_price (h₀ : curve 0 = X₀.base) (ha : AnalyticAt ℝ curve 0)
    {ρ : ℝ} (hr : 0 < ρ) (hs : ρ < F₀.disk) (j : ℕ) (hj : j ≤ N)
    (hx : X.Nonempty) {t : ℝ} (ht : ‖(t:ℂ)‖ ≤ ρ) :
    (2:ℝ)^(j+1+X.card) * ‖Bundle.view X₀.F u r (q^2) X (Y t j)‖ ≤
      ‖Translation.Packet.weight (feeAt (16*F₀.costBound) (2*((q^2)⁻¹/ρ)) (j+1)) t X‖ := by
  have hu := actual F₀ c W N h₀ ha hr hs j hj hx ht
  have hh : (t:ℂ) ∈ ball (0:ℂ) F₀.disk := mem_ball_zero_iff.mpr (ht.trans_lt hs)
  rw [curveAt,← (F₀.branch.curve.recover hh (stop N)).2,Scalar.extend_embed,slot_real,
    Scalar.embed_norm] at hu
  exact hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Order
end
