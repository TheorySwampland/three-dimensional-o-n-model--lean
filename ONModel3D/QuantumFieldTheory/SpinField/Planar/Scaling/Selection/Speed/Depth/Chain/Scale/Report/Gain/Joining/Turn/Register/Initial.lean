module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Trajectory
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Euclidean.First

/-! Read the initial layer in the previous common disk before any sites are marked. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw

open Acceleration
open Acceleration.Euclidean (Operations source seed beginData allowance allowance_le)

open Filter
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
open Menu (Column Signal)
variable {σ T : ℝ} {j i b k : ℕ} {A : Type} [Fintype A]
    {s : Signal A X₀.F u Δ σ} {h : Slot.Room X₀.F u θ (X₀.F.ratio.val^3)}
    {hw : η.val ≤ θ.val}
    (z : Column X₀ s h hw r m j i b k C T)
    (g : Acceleration.Cluster.Scheme X₀.F u r H δ m a)

open Recovery.Letter (Word)

variable (o : Operations X₀.F r H δ η θ C)
    (hp : Acceleration.Cluster.Paid X₀.F η a m H ((X₀.F.ratio.val^(a+n))^(3-d)) q)
    (curve : ℝ → Table.Map X₀.F.Tone)

open scoped NNReal
variable {ρ t : ℝ} {v₀ : Sheet Site (low Q Δ p)} {Y₀ : ℕ → Activity X₀.F u r}
set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 650000

theorem Trajectory.start (b : Trajectory X₀ z g o hp curve K ρ t v₀ Y₀)
    (h₁ : ‖(t,v₀)‖ₑ < (seed X₀ z g o hp.one).series.terms.radius)
    (h₂ : ‖(t,v₀)‖ₑ < (allowance X₀ o : ℝ≥0∞)) (hX : Connected H X) :
    Bundle.view X₀.F u r (q^2) X (Y₀ 0) = Bundle.extend X₀.F r g.room X
      (((o.insertion X hX).recipe (source X₀ z g)).series.sum (t,v₀)) := by
  rw [b.first,(seed X₀ z g o hp.one).evaluation hX.1 _ _ h₁]
  change ((beginData X₀ z g o).terms X).sum (t,v₀) = _
  rw [Bundle.StartData.terms,dite_eq_left (show (beginData X₀ z g o).keep X from hX)]
  have hm : (t,v₀) ∈ Metric.eball 0
      ((o.insertion X hX).recipe (source X₀ z g)).series.radius := by
    simpa using h₂.trans_le (allowance_le X₀ z g o hX)
  exact (((o.insertion X hX).recipe (source X₀ z g)).series.hasSum hm).mapL
    (Bundle.extend X₀.F r g.room X) |>.tsum_eq

theorem Trajectory.omit (b : Trajectory X₀ z g o hp curve K ρ t v₀ Y₀)
    (h₁ : ‖(t,v₀)‖ₑ < (seed X₀ z g o hp.one).series.terms.radius)
    (hX : ¬ Connected H X) :
    Bundle.view X₀.F u r (q^2) X (Y₀ 0) = 0 := by
  rcases Finset.eq_empty_or_nonempty X with rfl | hx
  · simp [Bundle.view]
  rw [b.first,(seed X₀ z g o hp.one).evaluation hx _ _ h₁]
  change ((beginData X₀ z g o).terms X).sum (t,v₀) = _
  rw [Bundle.StartData.terms,dite_eq_right (show ¬ (beginData X₀ z g o).keep X from hX)]
  simp [FormalMultilinearSeries.sum]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
