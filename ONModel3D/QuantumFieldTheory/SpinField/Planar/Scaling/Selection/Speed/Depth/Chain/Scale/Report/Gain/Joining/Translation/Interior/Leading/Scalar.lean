module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Summation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Jet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order.Evaluate
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Extract the actual first response of the forward reading. The observed normalization may differ from one even at order zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Leading

open Finset Filter Metric
open scoped Classical Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {x : ℕ → E} {C H s t : ℝ} {m : ℕ}

set_option maxHeartbeats 800000

open Network Network.Flow MeasureTheory
open Shield.Frontier.Letter
open Shield.Frontier.Letter.Activation (Record grade)
open Shield.Frontier.Letter.Activation.Record (Reading divided continuation charge)
open Scaling.Selection.Letter.Period.Magnetic (N)
open UniqueCFT.Report (Law)
open Shield.Frontier.Letter.Pairing (exponent)
open Real (exp)

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ : Wide} {B : ℝ} {X : Finset Site}
    {D : Record F W η θ B X} {T : Reading W} {δ : ℝ}
    {Ω I Z : Type} [MeasurableSpace Ω] [Fintype I] [Fintype Z] [DecidableEq I]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Ω → I → Law Z}
    {q : Law (I → Z)} {c : ℝ} {g : (I → Z) → ℝ}
    {u : ℝ → ℕ → N W}


open Shield.Frontier.Letter.Activation.Record (vacuum_radius)
open FormalMultilinearSeries

theorem response (hd : D.Decoupled T c μ Q g) (hq : Base μ Q q δ)
    (hg : ∀ i, g i ∈ Set.Icc 0 1) {y : N W} (hy : y ∈ grade D.used m) :
    HasDerivAt (continuation T θ y) (N.eval _ y (T θ 1) : ℂ) 0 := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ :=
    fun j => ContinuousMultilinearMap.mkPiRing ℂ (Fin j) (N.eval _ y (T θ j) : ℂ)
  have hp (j : ℕ) : p.coeff j = (N.eval _ y (T θ j) : ℂ) := by
    simp [p,FormalMultilinearSeries.coeff]
  have hv : HasFPowerSeriesAt (continuation T θ y) p 0 := by
    refine hasFPowerSeriesAt_iff.mpr ?_
    have hn : Tendsto (fun z : ℂ => ‖z‖) (𝓝 0) (𝓝 0) := by
      simpa using continuous_norm.tendsto (0:ℂ)
    filter_upwards [hn.eventually (vacuum_radius 0 (2*charge B δ η θ) 0)] with z hz
    have hb := hz.1
    rw [abs_of_nonneg (norm_nonneg _)] at hb
    simp only [zero_add,hp,smul_eq_mul]
    exact (hd.power_sum hq hg hb _ hy).congr_fun fun i => mul_comm _ _
  rw [← hp 1]
  exact hv.hasDerivAt

theorem slope {l : Filter ℝ} (hℓ : l ≤ 𝓝[≠] 0) {f : ℂ → ℂ} {b : ℂ}
    (hf : HasDerivAt f b 0) :
    Tendsto (fun t : ℝ => (f t - f 0) / t) l (𝓝 b) := by
  have h := hf.tendsto_slope_zero.comp (Acceleration.Order.real_tendsto.mono_left hℓ)
  simpa only [Function.comp_def,zero_add,smul_eq_mul,div_eq_mul_inv,mul_comm] using h

theorem difference {l : Filter ℝ} [l.NeBot] (hℓ : l ≤ 𝓝[≠] 0)
    {f p : ℂ → ℂ} {b : ℂ} (hf : AnalyticAt ℂ f 0) (hp : AnalyticAt ℂ p 0)
    (hz : f 0 = p 0) (ht : Tendsto (fun t : ℝ => (f t - p t)/t) l (𝓝 b)) :
    coeff f 1 - coeff p 1 = b := by
  have hd := slope hℓ (hf.differentiableAt.hasDerivAt.sub hp.differentiableAt.hasDerivAt)
  simp only [Pi.sub_apply,hz,sub_self,sub_zero] at hd
  simpa only [coeff,iteratedDeriv_one,Nat.factorial_one,Nat.cast_one,inv_one,one_mul]
    using tendsto_nhds_unique hd ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Leading
end
