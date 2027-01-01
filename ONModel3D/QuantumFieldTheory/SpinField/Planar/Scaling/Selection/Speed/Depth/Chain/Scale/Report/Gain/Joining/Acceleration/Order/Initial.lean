module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order.Equal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order.Germ

/-! Agreeing initial kernels on the smaller region can read
a pair of arbitrary agreeing fields on a larger one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Euclidean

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
    (g : Cluster.Scheme X₀.F u r H δ m a)

open Recovery.Letter (Word)

variable (o : Program X₀.F r H δ η θ C)
    (hp : Cluster.Paid X₀.F η a m H ((X₀.F.ratio.val^(a+n))^(3-d)) q)
    (curve : ℝ → Table.Map X₀.F.Tone)

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000

local notation "Input" => Sheet Site L
local notation "Output" => Activity X₀.F u r
open Acceleration.Order
variable {W : Set Site} {o' : Operations X₀.F r H δ η θ C}


theorem initial {W' : Set Site} (hW : W ⊆ W') (hq : 1 ≤ q)
    (c c' : Inputs o) (ho : ∀ t, (o.path c t).Agree (o.path c' t) W) :
    ∀ᶠ w : ℝ × Input × Input in 𝓝 0, w.2 ∈ points (low Q Δ p) W' →
      ((seriesAt X₀ z g o hq c) w.1 w.2.1,(seriesAt X₀ z g o hq c') w.1 w.2.2) ∈
        graph X₀.F u r q W := by
  have hh := Metric.eball_mem_nhds (0 : ℝ × Input) (ENNReal.coe_pos.mpr (seed X₀ z g o.base hq).cutoff_pos)
  filter_upwards [pair_left.eventually hh,pair_right.eventually hh] with w h₁ h₂ hv X hn hx
  have he (c : Inputs o) (v : Input)
      (h : (w.1,v) ∈ Metric.eball 0 ((seed X₀ z g o.base hq).cutoff : ℝ≥0∞)) :=
    (seed X₀ z g (o.path c w.1) hq).evaluation hn w.1 v
      ((mem_eball_zero_iff.mp h).trans_le (seed_radius X₀ z g o.base hq (o.bound c w.1)))
  refine ((he c _ h₁).trans ?_).trans (he c' _ h₂).symm
  exact tsum_congr (source_eq X₀ z g (o.path c w.1)
    ((o.bound c w.1).trans (o.bound c' w.1).symm) (ho w.1) hx w.1 w.2.1 w.2.2 (points_mono hW hv))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Euclidean
end
