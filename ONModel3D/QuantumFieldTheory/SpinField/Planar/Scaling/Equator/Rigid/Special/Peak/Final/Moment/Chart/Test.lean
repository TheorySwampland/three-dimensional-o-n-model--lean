module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Chart.Level
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Unit.Read
import Mathlib.Tactic.NormNum

/-! The sensor remains supported in its own unit ball and both moving profiles are continuous. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut kernel)
open QFTInfra.Foundation (Point radius)
open Source.Lattice (Window scalePrice)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {F : Frame} {B ρ L m K : ℝ}
    {c x : Point 2} {ω g : Point 2 → ℝ}


theorem regular_continuous {f : Point 2 → ℝ} {K : ℝ}
    (h : ∀ y z, dist y z ≤ 1 → |f y-f z| ≤ K*dist y z^(1/8:ℝ)) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have hd : Tendsto (fun y => dist y x) (𝓝 x) (𝓝 0) :=
    by simpa only [id_eq,dist_self] using ((continuous_id.dist (continuous_const (y := x))).continuousAt (x := x)).tendsto
  have he := (hd.rpow_const (Or.inr (by norm_num : (0:ℝ) ≤ 1/8))).const_mul K
  rw [zero_rpow (by norm_num : (1/8:ℝ) ≠ 0),mul_zero] at he
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' ?_ ?_ he)
  · exact Eventually.of_forall fun _ => dist_nonneg
  filter_upwards [hd.eventually_le_const zero_lt_one] with y hy
  rw [Real.dist_eq]
  exact h y _ hy

namespace Test

variable (h : Test B x g)
include h

theorem oscillation (hb : 0 < B) (y z : Point 2) :
    |Unit.test B g y - Unit.test B g z| ≤ dist y z^(1/8:ℝ) := by
  have ht := h.smooth (B • y) (B • z)
  rwa [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hb,
    mul_div_cancel_left₀ _ hb.ne',← dist_eq_norm] at ht

theorem support (hb : 0 < B) :
    Function.support (Unit.test B g) ⊆ Metric.closedBall x 1 := by
  intro y hy
  have ht : dist (B • y) (B • x) ≤ B := h.localized hy
  rwa [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hb,
    mul_le_iff_le_one_right hb,← dist_eq_norm] at ht

theorem continuous (hb : 0 < B) : Continuous (Unit.test B g) :=
  regular_continuous (K := 1) fun y z _ => by simpa only [one_mul] using h.oscillation hb y z

end Test

namespace Shape

variable (s : Shape B ρ L c ω) (r : Range B ρ L c x m)
include s r

theorem continuous : Continuous (Unit.lengths B ω) :=
  regular_continuous (K := 10) (s.oscillation r)

end Shape

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
