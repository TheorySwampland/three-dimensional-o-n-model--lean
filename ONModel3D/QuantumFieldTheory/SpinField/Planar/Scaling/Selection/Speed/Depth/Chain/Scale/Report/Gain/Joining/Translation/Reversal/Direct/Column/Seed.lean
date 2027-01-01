module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Local.Seed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Boundary.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frozen.Row

/-! The free control evaluates the same insertion series with the menu set to zero, before any support restriction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Repair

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
    {o : Euclidean.Program X₀.F r H δ η θ C}
    {hp : Acceleration.Cluster.Paid X₀.F η a m H ((X₀.F.ratio.val^(a+n))^(3-d)) q}
    {curve : ℝ → Table.Map X₀.F.Tone}

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000



open Finset
open Recovery.Letter (Word)
open Acceleration.Support (Space)
open Acceleration.Bundle (Sheet)
open Turn.Draw.Local (Panel)

variable (Q₀ : Word A m → Space X₀.F (r/2) r {0})
    (R : Word A m → low Q Δ p)
    (Y : Panel X₀ z g o hp curve M P D)

local notation "L₀" => low Q Δ p
local notation "E₀" => Space X₀.F (r/2) r {0}

open Acceleration.Euclidean (allowance_le allowance_pos seed_radius same_allowance limit_scale beginData seriesAt)
open Shield.Final.Frozen (line)
open Turn.Draw.Local (localSeed view_seed)

variable (o hp) in
theorem free_seed :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ c : Inputs o, ∀ W X : Finset Site,
      ∀ hX : Connected H X, X ⊆ W →
        line q (localSeed X₀ z g o hp.one (c,some W) t 0) X =
          Bundle.extend X₀.F r g.room X
            ((((o.path c t).insertion X hX).recipe (Euclidean.source X₀ z g)).series.sum
              (t,0)) := by
  have ht : Tendsto (fun t : ℝ => ‖t‖) (𝓝 0) (𝓝 0) := by
    simpa only [norm_zero] using continuous_norm.tendsto (0:ℝ)
  filter_upwards [limit_scale ht (ENNReal.coe_pos.mpr (Euclidean.seed X₀ z g o.base hp.one).cutoff_pos),
    limit_scale ht (ENNReal.coe_pos.mpr (Euclidean.allowance_pos X₀ o.base))]
    with t h₁ h₂ c W X hX hW
  have hx : ‖(t,(0 : Sheet Site (low Q Δ p)))‖ₑ ≤ ENNReal.ofReal ‖t‖ := by
    rw [← ofReal_norm,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
  have hi := (hx.trans_lt h₁).trans_le (seed_radius X₀ z g o.base hp.one (o.bound c t))
  rw [← same_allowance X₀ o.base (o.bound c t)] at h₂
  rw [line,view_seed X₀ z g o hp.one c t 0 hW,seriesAt,
    (Euclidean.seed X₀ z g (o.path c t) hp.one).evaluation hX.1 _ _ hi]
  change ((beginData X₀ z g (o.path c t)).terms X).sum _ = _
  rw [Bundle.StartData.terms,dite_eq_left (show (beginData X₀ z g (o.path c t)).keep X from hX)]
  have hm : (t,(0 : Sheet Site (low Q Δ p))) ∈ Metric.eball 0
      (((o.path c t).insertion X hX).recipe (Euclidean.source X₀ z g)).series.radius := by
    simpa using (hx.trans_lt h₂).trans_le (allowance_le X₀ z g (o.path c t) hX)
  exact ((((o.path c t).insertion X hX).recipe (Euclidean.source X₀ z g)).series.hasSum hm).mapL
    (Bundle.extend X₀.F r g.room X) |>.tsum_eq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Repair
end
