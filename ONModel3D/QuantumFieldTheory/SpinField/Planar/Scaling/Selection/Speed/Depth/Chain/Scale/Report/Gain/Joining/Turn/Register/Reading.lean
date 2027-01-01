module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Observed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Euclidean.Common

/-! Use one neighborhood for all initial operations with the same
bound. Both measurement stages refer to the very same trajectory. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw

open Acceleration
open Acceleration.Euclidean (Operations allowance_pos allowance seed limit_scale seed_radius same_allowance)

open Filter Network Network.Flow
open scoped Topology Classical ENNReal NNReal
open Network.Eliminate (low)
open Calibration.High (Supply)
open Menu (Column Signal)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u r : ℝ} [FiniteDimensional ℝ (low Q Δ p)] {η θ : Wide}
    (X₀ : Supply κ Q Δ p d u η)
    {M a m n : ℕ} {H δ C P D σ T q : ℝ} {j i b k : ℕ} {A : Type} [Fintype A]
    {s : Signal A X₀.F u Δ σ} {h : Slot.Room X₀.F u θ (X₀.F.ratio.val^3)}
    {hw : η.val ≤ θ.val}
    (z : Column X₀ s h hw r m j i b k C T)
    (g : Acceleration.Cluster.Scheme X₀.F u r H δ m a)
    (o : Operations X₀.F r H δ η θ C)
    (hp : Acceleration.Cluster.Paid X₀.F η a m H ((X₀.F.ratio.val^(a+n))^(3-d)) q)
    (curve : ℝ → Table.Map X₀.F.Tone)

local notation "L" => low Q Δ p
local notation "B" => X₀.F.ratio.val

set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 850000

theorem common_reading {K ρ : ℝ} (hK : 0 < K) (hr : 0 ≤ ρ) (hr' : ρ ≤ 1)
    (h₀ : curve 0 = X₀.base) (ha : AnalyticAt ℝ curve 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ o' : Operations X₀.F r H δ η θ C, o'.bound = o.bound →
      ∀ v Y, Trajectory X₀ z g o' hp curve K ρ t v Y →
        Reading X₀ z g o' curve (q := q) (n := n) t v Y := by
  have ht : Tendsto (fun t : ℝ => ‖t‖) (𝓝 0) (𝓝 0) := by
    simpa only [norm_zero] using continuous_norm.tendsto (0:ℝ)
  have hh : Tendsto (fun t : ℝ => K*‖t‖) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using ht.const_mul K
  have hv : Tendsto (fun t : ℝ => max ‖t‖ (K*‖t‖)) (𝓝 0) (𝓝 0) := by
    simpa only [max_self] using ht.max hh
  have hu : ContinuousAt (Bundle.prepare X₀ r n curve) 0 :=
    (Bundle.prepare_analytic X₀ h₀ ha).continuousAt
  have hT : Tendsto (fun t : ℝ => ‖Bundle.prepare X₀ r n curve t‖*(K*‖t‖))
      (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using hu.tendsto.norm.mul hh
  filter_upwards [limit_scale hv (ENNReal.coe_pos.mpr (seed X₀ z g o hp.one).cutoff_pos),
    limit_scale hv (ENNReal.coe_pos.mpr (allowance_pos X₀ o)),
    limit_scale hT (Draw.expansion g η hp).series.radius] with t h₁ h₂ h₃
  intro o' he v Y b
  have hx : ‖(t,v)‖ₑ ≤ ENNReal.ofReal (max ‖t‖ (K*‖t‖)) := by
    rw [← ofReal_norm,Prod.norm_def]
    exact ENNReal.ofReal_le_ofReal (max_le_max le_rfl b.small)
  have hi := (hx.trans_lt h₁).trans_le (seed_radius X₀ z g o hp.one he)
  rw [← same_allowance X₀ o he] at h₂
  have hy (l : ℕ) : ‖((0:ℝ),Bundle.prepare X₀ r n curve t (Y l))‖ₑ <
      (Draw.expansion g η hp).series.terms.radius := by
    refine lt_of_le_of_lt ?_ h₃
    rw [← ofReal_norm,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left
      ((b.bound l).trans ?_) (norm_nonneg _))
    exact mul_le_of_le_one_right (mul_nonneg hK.le (norm_nonneg _)) (pow_le_one₀ hr hr')
  refine ⟨fun _ h => b.start X₀ z g o' hp curve hi (hx.trans_lt h₂) h,
    ?_,fun l _ _ hS hX => b.layer X₀ z g o' hp curve l (hy l) hS hX⟩
  rintro (_ | l) X hX
  · exact b.omit X₀ z g o' hp curve hi hX
  exact b.absent X₀ z g o' hp curve l (hy l) hX

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
