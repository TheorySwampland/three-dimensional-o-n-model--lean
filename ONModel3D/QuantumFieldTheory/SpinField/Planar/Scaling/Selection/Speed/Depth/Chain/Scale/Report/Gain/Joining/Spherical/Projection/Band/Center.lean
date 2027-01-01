module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Band.Perturb
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Use continuity only after projection. A translated graph
need not be close in total variation to the untranslated graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Critical Network Network.Flow
open Network.Flow.Slot (Mass)
open Network.Eliminate (low)
open Calibration.High (Supply)
open QFTInfra.Foundation (Point)
open Acceleration
open Acceleration.Shift

namespace Band

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    (X : Supply κ Q Δ p d u η)

local notation "E" => Mass X.F u
local notation "U" => low Q Δ p
local notation "B" => X.F.ratio.val
local notation "W" => Table.Map X.F.Tone

theorem close_to_zero {V : Type*} [NormedAddCommGroup V] {f : Point 2 → V}
    (h : ContinuousAt f 0) : Tendsto (fun z => ‖f 0 - f z‖) (𝓝 0) (𝓝 0) := by
  simpa only [sub_self,norm_zero] using (h.tendsto.const_sub (f 0)).norm

set_option maxRecDepth 4096 in
theorem continuity :
    ∃ c > (0:ℝ), ∀ z : Point 2, ‖z‖ ≤ c → ‖1 - Shift.read X.m z‖ ≤ 1/8 := by
  have h := (model X).finite
  have he : Shift.read X.m 0 = 1 := ContinuousLinearMap.ext h.zero
  have hc : ContinuousAt (Shift.read X.m) 0 := continuousAt_clm_apply.mpr h.continuous_read
  have hd : Tendsto (fun z => ‖1 - Shift.read X.m z‖) (𝓝 0) (𝓝 0) := by
    have ht := close_to_zero (V := U →L[ℝ] U) (f := Shift.read X.m) hc
    rwa [he] at ht
  have hm : {z : Point 2 | ‖1 - Shift.read X.m z‖ ≤ 1/8} ∈ 𝓝 0 :=
    hd.eventually_le_const (by norm_num : (0:ℝ) < 1/8)
  obtain ⟨c,hc',hv⟩ := Metric.mem_nhds_iff.mp hm
  refine ⟨c/2,half_pos hc',fun z hz => hv ?_⟩
  rw [Metric.mem_ball,dist_zero_right]
  linarith

theorem projection {L : U →L[ℝ] E} {z : Point 2}
    (hz : ‖1 - Shift.read X.m z‖ ≤ 1/8) (he : ‖X.m.Q‖ * ‖L - packet X.m‖ ≤ 1/8) :
    ‖1 - X.m.Q.comp ((move z).comp L)‖ ≤ 1/4 := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Shift.read X.m z) _).trans ?_
  rw [norm_sub_rev (Shift.read X.m z)]
  have hu : X.m.Q.comp ((move z).comp L) - Shift.read X.m z =
      X.m.Q.comp ((move z).comp (L-packet X.m)) := by
    refine ContinuousLinearMap.ext fun x => ?_
    simp only [Shift.read,_root_.sub_apply,ContinuousLinearMap.comp_apply,map_sub]
  rw [hu]
  have h₀ := ((move (F := X.F) (u := u) z).opNorm_comp_le (L-packet X.m)).trans
    (mul_le_of_le_one_left (norm_nonneg (L-packet X.m)) (Shift.norm_le z))
  have h₁ := (X.m.Q.opNorm_comp_le _).trans
    ((mul_le_mul_of_nonneg_left h₀ (norm_nonneg X.m.Q)).trans he)
  linarith only [hz,h₁]

end Band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
