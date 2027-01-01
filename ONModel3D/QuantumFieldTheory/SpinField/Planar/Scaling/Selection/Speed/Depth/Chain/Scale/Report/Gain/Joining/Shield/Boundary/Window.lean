module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Boundary.Start

/-! One real neighborhood works for every region, stopping depth, and choice of input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw.Local.Panel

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

open Acceleration.Euclidean (limit_scale allowance_pos allowance_le seed_radius same_allowance)

variable (F₀ : Panel X₀ z g o hp curve M P D)

theorem prefixes (h₀ : curve 0 = X₀.base) (ha : AnalyticAt ℝ curve 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ c W N, F₀.Prefix c W N t := by
  let K := F₀.costBound
  have ht : Tendsto (fun t : ℝ => ‖t‖) (𝓝 0) (𝓝 0) := by
    simpa only [norm_zero] using continuous_norm.tendsto (0:ℝ)
  have hh : Tendsto (fun t : ℝ => K*‖t‖) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using ht.const_mul K
  have hv : Tendsto (fun t : ℝ => max ‖t‖ (K*‖t‖)) (𝓝 0) (𝓝 0) := by
    simpa only [max_self] using ht.max hh
  have hu : ContinuousAt (Bundle.prepare X₀ r n curve) 0 :=
    (Bundle.prepare_analytic (r := r) (n := n) X₀ h₀ ha).continuousAt
  have hT : Tendsto (fun t : ℝ => ‖Bundle.prepare X₀ r n curve t‖*(K*‖t‖))
      (𝓝 0) (𝓝 0) := by simpa only [mul_zero] using hu.tendsto.norm.mul hh
  filter_upwards [F₀.controlled,
    limit_scale hv (ENNReal.coe_pos.mpr (seed X₀ z g o.base hp.one).cutoff_pos),
    limit_scale hv (ENNReal.coe_pos.mpr (allowance_pos X₀ o.base)),
    limit_scale hT (Draw.expansion g η hp).series.radius] with t hc h₁ h₂ h₃ c W N
  let v := F₀.vector (stop N) t (c,some W)
  have hx : ‖(t,v)‖ₑ ≤ ENNReal.ofReal (max ‖t‖ (K*‖t‖)) := by
    rw [← ofReal_norm,Prod.norm_def]
    exact ENNReal.ofReal_le_ofReal (max_le_max le_rfl (F₀.branch.input_le hc.1.disk _ _))
  have hi := (hx.trans_lt h₁).trans_le (seed_radius X₀ z g o.base hp.one (o.bound c t))
  rw [← same_allowance X₀ o.base (o.bound c t)] at h₂
  refine F₀.of_radius c W N hc hi (hx.trans_lt h₂) (fun l => ?_)
  refine lt_of_le_of_lt ?_ h₃
  rw [← ofReal_norm,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact (lp.norm_apply_le_norm ENNReal.top_ne_zero _ (c,some W)).trans
    (F₀.branch.common_le hc.1.disk (stop N) l)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw.Local.Panel
end
