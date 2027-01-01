module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Order.Readout
import Mathlib.Tactic.Positivity

/-! For the fixed program the terminal error depends only on
the remaining number of levels and the price of the support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw

open Filter Acceleration
open Acceleration.Euclidean (Program Inputs seed tilt source)
open scoped Topology

open scoped Classical ENNReal
open Network Network.Flow
open Network.Flow.Slot (Mass Local)

open Stress.Fixed.Construction.Mesh.Root (embed)
open Support (Space Fiber Carrier)
variable {κ : Type} {F : Frame κ} {u v r : ℝ} {η θ : Wide} {X : Finset Site}

open scoped Classical
open ContinuousLinearMap (fst snd)
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ}

variable {C K : ℝ}

open Network.Eliminate (low)
open Calibration.High (Supply)
variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    (X₀ : Supply κ Q Δ p d u η)

open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Acceleration.Bundle (Activity Sheet)
open Network.Flow.Slot (scale)
open Lag (Collar)

variable {M a β m w : ℕ} {H δ q P D : ℝ}

local notation "E" => Mass X₀.F u
local notation "L" => low Q Δ p
local notation "B" => X₀.F.ratio.val

open Precision.Count (Connected)
open Acceleration.Menu (Column Signal)
variable {σ T : ℝ} {j i b k : ℕ} {A : Type} [Fintype A]
    {s : Signal A X₀.F u Δ σ} {h : Slot.Room X₀.F u θ (X₀.F.ratio.val^3)}
    {hw : η.val ≤ θ.val}
    (z : Column X₀ s h hw r m j i b k C T)
    (g : Acceleration.Cluster.Scheme X₀.F u r H δ m a)

open Recovery.Letter (Word)

variable (o : Program X₀.F r H δ η θ C)
    (hp : Acceleration.Cluster.Paid X₀.F η a m H ((X₀.F.ratio.val^(a+n))^(3-d)) q)
    (curve : ℝ → Table.Map X₀.F.Tone)

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000

local notation "Input" => Sheet Site L
local notation "Output" => Activity X₀.F u r

namespace Atlas

variable {X₀ z g o hp curve}

variable (F₀ : Atlas X₀ z g o hp curve M P D) {t : ℝ}

variable {N : ℕ} {W : Set Site}

open Metric
variable (X : Finset Site) (ℓ : Space X₀.F u r X →L[ℝ] ℝ)

theorem stop_error (c : Inputs o) {l N : ℕ} (hl : l ≤ N) {t : ℂ}
    (ht : t ∈ Metric.ball 0 F₀.disk) :
    ‖F₀.observe X ℓ c (stop N) l t - F₀.observe X ℓ c full l t‖ ≤
      ‖ℓ‖*(Bundle.weight (q^2) X)⁻¹*(4*Acceleration.price (P+1) F₀.cost*
        Acceleration.rate (B^(a+n)) D d^l/2^(N-l)) := by
  let ψ := Acceleration.Order.read c (ℓ.comp (Bundle.view X₀.F u r (q^2) X))
  have hψ : ‖ψ‖ ≤ ‖ℓ‖*(Bundle.weight (q^2) X)⁻¹ :=
    (Acceleration.Order.read_bound _ _).trans ((ℓ.opNorm_comp_le _).trans
      (mul_le_mul_of_nonneg_left (Bundle.view_norm (sq_pos_of_pos (one_pos.trans_le hp.one)) X)
        (norm_nonneg _)))
  change ‖ψ _ - ψ _‖ ≤ _
  rw [← map_sub]
  exact (ψ.le_of_opNorm_le hψ _).trans
    (mul_le_mul_of_nonneg_left (F₀.branch.curve.path.B_error ht hl)
      ((norm_nonneg ψ).trans hψ))

end Atlas

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
