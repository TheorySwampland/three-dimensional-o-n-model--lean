module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Cap.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Whole
import Mathlib.Tactic.Linarith

/-! In the actual field law one smooth cap paired with the entire
sphere has the same distribution at every center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe

open Critical Filter MeasureTheory Set Real
open QFTInfra.Foundation (Point)
open Selection.Letter.Packet.Field.Plane (zeroMirror)
open scoped Topology InnerProductSpace

variable {μ : FieldLaw 2} {c Δ : ℝ}

theorem below_weight (Δ : ℝ) : Below Δ (weight (3-Δ)) :=
  ⟨(smooth_weight _).continuous.measurable,fun _ => ⟨(weight_pos _ _).le,le_rfl⟩⟩

theorem below_local (Δ s : ℝ) (a : Point 2) : Below Δ (localWeight Δ s a) :=
  ⟨(smooth_localWeight _ _ _).continuous.measurable,fun x =>
    ⟨mul_nonneg (weight_pos _ _).le (cap_mem s a x).1,
      mul_le_of_le_one_right (weight_pos _ _).le (cap_mem s a x).2⟩⟩

theorem carries_local (Δ s : ℝ) {a b : Point 2} (ha : a ≠ b) :
    Carries Δ b (localWeight Δ s a) (localWeight Δ s (turn b a)) := by
  intro x hx
  rw [localWeight,localWeight,← mul_assoc,carries_weight Δ b _ hx,cap_turn s ha hx]

def patch (hu : Stress.UnitCovariance (μ.map fun x => c • x) Δ) (s : ℝ) (a : Point 2) :=
  window hu (smooth_localWeight Δ s a)

variable (hu : Stress.UnitCovariance (μ.map fun x => c • x) Δ)
    (hΔ : Δ ∈ Ioo (0:ℝ) (3/2))

include hΔ

theorem reads_patch (s : ℝ) (a : Point 2) : Reads hu (localWeight Δ s a) (patch hu s a) :=
  reads_window hu hΔ (smooth_localWeight Δ s a) (below_local Δ s a)

theorem reads_whole (hz : MeasurePreserving zeroMirror μ.toMeasure μ.toMeasure) :
    Reads hu (weight (3-Δ)) (wholeLp hu hz) := by
  refine ⟨Sphere.round (3-Δ),⟨fun n => ⟨(Sphere.round _ n).continuous.measurable,?_⟩,?_⟩,?_⟩
  · intro x
    rw [round_apply]
    exact ⟨mul_nonneg (weight_pos _ _).le (smoothTransition.nonneg _),
      mul_le_of_le_one_right (weight_pos _ _).le (smoothTransition.le_one _)⟩
  · filter_upwards with x
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop
      (Critical.Interaction.radius x ^ 2)] with n hn
    rw [round_apply,smoothTransition.one_of_one_le (by linarith only [hn]),mul_one]
  exact (round_limit hu hz hΔ).congr fun n =>
    Lp.ext ((roundSample_ae hu n).trans (valued_ae hu _).symm)

theorem patch_law (hc : Stress.ConformalLaw (μ.map fun x => c • x) Δ)
    (hz : MeasurePreserving zeroMirror μ.toMeasure μ.toMeasure) (s : ℝ) (a : Point 2) :
    joint (wholeLp hu hz) (patch hu s 0) = joint (wholeLp hu hz) (patch hu s a) := by
  by_cases ha : a = 0
  · rw [ha]
  obtain ⟨b,hb,rfl⟩ := turn_origin ha
  exact Reads.transformed hc hΔ (smooth_weight _) (smooth_localWeight Δ s 0)
    (below_weight Δ) (below_local Δ s 0) (carries_weight Δ b) (carries_local Δ s hb.symm)
    (reads_whole hu hΔ hz) (reads_patch hu hΔ s 0)
    (reads_whole hu hΔ hz) (reads_patch hu hΔ s _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe
end
