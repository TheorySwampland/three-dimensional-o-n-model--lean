module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Aperture.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Column.Seed

/-! A single neighborhood works for every connected packet and every stopping depth. Both the charged menu and the empty menu lie inside the actual series radius. -/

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

theorem trials (h₀ : curve 0 = X₀.base) (ha : AnalyticAt ℝ curve 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), Y.Controlled t ∧
      ∀ (c : Inputs o) (W : Finset Site) (N : ℕ) (X : Finset Site) (hX : Connected H X), X ⊆ W →
        let R₀ := (((o.path c t).insertion X hX).recipe (Euclidean.source X₀ z g)).series
        let v := Y.vector (stop N) t (c,some W)
        (t,v) ∈ Metric.eball 0 R₀.radius ∧ (t,(0 : Sheet Site (low Q Δ p))) ∈ Metric.eball 0 R₀.radius ∧
        line q (Y.array (stop N) t (c,some W) 0) X =
          Bundle.extend X₀.F r g.room X (R₀.sum (t,v)) ∧
        line q (localSeed X₀ z g o hp.one (c,some W) t 0) X =
          Bundle.extend X₀.F r g.room X (R₀.sum (t,0)) := by
  let K := Y.costBound
  have ht : Tendsto (fun t : ℝ => ‖t‖) (𝓝 0) (𝓝 0) := by
    simpa only [norm_zero] using continuous_norm.tendsto (0:ℝ)
  have hv : Tendsto (fun t : ℝ => max ‖t‖ (K*‖t‖)) (𝓝 0) (𝓝 0) := by
    have hh : Tendsto (fun t : ℝ => K*‖t‖) (𝓝 0) (𝓝 0) := by
      simpa only [mul_zero] using ht.const_mul K
    simpa only [max_self] using ht.max hh
  filter_upwards [Y.controlled,Y.prefixes h₀ ha,free_seed (z := z) (g := g) o hp,
    limit_scale hv (ENNReal.coe_pos.mpr (allowance_pos X₀ o.base))] with t hc hh hf ht'
  refine ⟨hc,?_⟩
  intro c W N X hX hW R₀ v
  have h := hh c W N
  rw [← same_allowance X₀ o.base (o.bound c t)] at ht'
  have hv' : ‖(t,v)‖ₑ < R₀.radius := by
    have hb : ‖(t,v)‖ₑ ≤ ENNReal.ofReal (max ‖t‖ (K*‖t‖)) := by
      rw [← ofReal_norm,Prod.norm_def]
      exact ENNReal.ofReal_le_ofReal (max_le_max le_rfl h.solve.1)
    exact (hb.trans_lt ht').trans_le (allowance_le X₀ z g (o.path c t) hX)
  have h₁ : ‖(t,(0 : Sheet Site (low Q Δ p)))‖ₑ ≤ ‖(t,v)‖ₑ := by
    rw [← ofReal_norm,← ofReal_norm,Prod.norm_def,Prod.norm_def,norm_zero,
      max_eq_left (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (le_max_left ..)
  exact ⟨by simpa using hv',by simpa using h₁.trans_lt hv',h.initial X hX hW,hf c W X hX hW⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Repair
end
