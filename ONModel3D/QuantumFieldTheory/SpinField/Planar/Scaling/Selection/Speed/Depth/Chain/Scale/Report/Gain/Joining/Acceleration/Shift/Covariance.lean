module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Shift.Trace
import Mathlib.Tactic.Linarith

/-! Derive translation covariance of the limiting representative
using only finite shifted templates. For any fixed displacement
one may omit a finite number of exceptional dilation levels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Shift

open Filter
open scoped Topology

open QFTInfra.Foundation (Point)
open Network.Flow Network.Flow.Slot Calibration.High

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {F : Frame κ} {u γ : ℝ} {η : Wide} {h : Room F u η γ} {p : Placement F u}
    {H U : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup U] [NormedSpace ℝ U] (m : Panel h p H U)

local notation "E" => Mass F u

structure FiniteRead : Prop where
  origin : ∀ n, n ≠ 0 → ∀ x, sample m 0 n x = motion m n x
  continuous : ∀ n, n ≠ 0 → ∀ x, ContinuousAt (fun z => sample m z n x) 0
  step : ∀ z : Point 2, ‖z‖ ≤ 1/6 → ∀ᶠ n : ℕ in atTop, ∀ x,
    sample m (F.ratio.val⁻¹ • z) (n+1) x = motion m 1 (sample m z n x)

namespace FiniteRead

variable [CompleteSpace H] {m} (w : FiniteRead m)
include w

theorem zero (x : U) : read m 0 x = x := by
  obtain ⟨C,_,he⟩ := propagation m
  choose L hm hL using he
  refine tendsto_nhds_unique (approaches hm hL 0 x) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [w.origin n hn]
  apply m.injective
  rw [motion_read,← hm,(L n).apply_symm_apply]

theorem continuous_read (x : U) : ContinuousAt (fun z => read m z x) 0 := by
  obtain ⟨C,_,he⟩ := propagation m
  choose L hm hL using he
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨n,hn₀,hn⟩ := ((eventually_ne_atTop 0).and
    ((margin_zero m C x).eventually_lt_const (by linarith : 0 < ε/3))).exists
  let y := (L n).symm x
  obtain ⟨δ,hδ,hp⟩ := Metric.continuousAt_iff.mp (w.continuous n hn₀ y) (ε/3) (by linarith)
  refine ⟨δ,hδ,fun z hz => ?_⟩
  have h₀ := uniform hm hL 0 n x
  have hz' := uniform hm hL z n x
  have hu : dist (sample m z n y) (sample m 0 n y) < ε/3 := hp hz
  refine (dist_triangle (read m z x) (sample m z n y) (read m 0 x)).trans_lt ?_
  rw [dist_comm (read m z x)]
  exact (add_le_add hz' ((dist_triangle _ (sample m 0 n y) _).trans
    (add_le_add hu.le h₀))).trans_lt (by linarith only [hn])

theorem covariance {z : Point 2} (hz : ‖z‖ ≤ 1/6) (x : U) :
    read m (F.ratio.val⁻¹ • z) (motion m 1 x) = motion m 1 (read m z x) := by
  obtain ⟨C,_,he⟩ := propagation m
  choose L hm hL using he
  have hp := (approaches hm hL (F.ratio.val⁻¹ • z) (motion m 1 x)).comp
    (tendsto_add_atTop_nat 1)
  have hq := ((motion m 1).continuous.tendsto _).comp (approaches hm hL z x)
  refine tendsto_nhds_unique hp (hq.congr' ?_)
  filter_upwards [w.step z hz] with n hn
  have hi : (L (n+1)).symm (motion m 1 x) = (L n).symm x := by
    apply (L (n+1)).injective
    apply m.injective
    rw [(L (n+1)).apply_symm_apply,motion_read,pow_one,hm,pow_succ' m.t n,mul_apply_eq_comp,
      ← hm n,(L n).apply_symm_apply]
  simp only [Function.comp_apply,hi,hn]

end FiniteRead
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Shift
end
