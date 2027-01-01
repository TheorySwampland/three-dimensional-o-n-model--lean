module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Witness
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Real
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize.Positive
import Mathlib.Tactic.FunProp

/-! The forward and reverse series use the same real parameter. Their radii only use the fixed costs, even if the actual kernels vary with that parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Filter Network Network.Flow MeasureTheory
open scoped Classical Topology
open Scaling.Selection.Letter.Period.Magnetic (N)
open UniqueCFT.Report (Law)
open Route.Trace (State Kernels record tracked measurable_tracked forget measurable_forget)
open Shield.Zoom (Columns)
open Acceleration.Support (unit)
open Translation (Tilt)
open Real (exp)

variable {κ : Type} {F : Frame κ} {η θ a b : Wide} {B : ℝ}
    {A I Z : Type} [Fintype A] [MeasurableSpace A] [Nonempty A]
    [Fintype I] [DecidableEq I] [Fintype Z]
    {u r C K : ℝ} (Z₀ : Tilt A) (b₀ : Columns A F u r θ) (z : Z)
    (P : Kernels I Z F u r Z₀.zone η θ B C K)
    (G : Route.Body I Z F u r Z₀.zone η θ B K)
    (R : Reading (Label.State I Z F u r Z₀.zone))
    {t L δ δ₀ c₀ : ℝ} {U : Finset Site}
    (ha : η.val < a.val) (hab : a.val < b.val) (hb : b.val < θ.val)

variable {Ω J V : Type} [MeasurableSpace Ω] [Fintype J] [DecidableEq J]
    [Fintype V] {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Ω → J → Law V}
    {q : Law (J → V)} {g : (J → V) → ℝ}

structure TrialFee (δ₀ L t : ℝ) : Prop where
  forward : exp (2*charge (B+K) δ₀ a b*|t|) ≤ 3/2
  reverse : δ₀⁻¹*(((record P).tighten (ha.trans hab) hb).majorant
    (exp θ.val*seedCost (∑ i, ‖b₀.column i‖) L)^2)*|t| ≤ 1/2

omit [Nonempty A] in
theorem trial_radius (B C K δ₀ : ℝ) (I Z : Type) [Fintype I] [DecidableEq I] [Fintype Z]
    (hd : Z₀.Disk δ L) :
    ∀ᶠ t : ℝ in 𝓝 0, |t| < δ ∧
      ∀ P : Kernels I Z F u r Z₀.zone η θ B C K, TrialFee Z₀ b₀ P ha hab hb δ₀ L t := by
  have hlim (c : ℝ) : Tendsto (fun t : ℝ => c*|t|) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun t : ℝ => c*|t|) by fun_prop).tendsto 0
  let e := Acceleration.Start.factor (B+K) (θ.val-b.val)
  let f := exp θ.val*seedCost (∑ i, ‖b₀.column i‖) L
  let k := δ₀⁻¹*(2*(2*(exp (4*e)*f^2*(2*e))))^2
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hd.pos,
    vacuum_radius 0 (2*charge (B+K) δ₀ a b) 0,
    (hlim k).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with t ht hv hk
  exact ⟨by simpa only [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] using ht,
    fun _ => ⟨hv.1,le_of_lt hk⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
