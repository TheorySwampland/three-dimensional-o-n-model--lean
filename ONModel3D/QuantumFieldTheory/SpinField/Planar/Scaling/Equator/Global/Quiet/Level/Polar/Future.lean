module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Polar.Sweep
import Mathlib.Tactic.Linarith

/-! A bounded trace and every strict interior rotation can be read
from the open future. The entire angular integral inherits this property
by closed convexity of the space of future readings. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Polar

open Critical MeasureTheory Real Set
open Dyson (rotated rotated_ae rotated_continuous primitive sweep)
open Recovery.Strong.Magnetic (info info_le info_mono)
open Recovery.Plane (future space)

variable {Q : FieldLaw 2} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {j : space Q →ₗᵢ[ℂ] H} {c : ℝ}
    {X : Field 2 → ℝ} (h : TraceAction M j c X)

include h

theorem trace_inside {a : ℝ} (ha : a ∈ Ico 0 π) :
    AEStronglyMeasurable[info future] (X ∘ tiltField a) Q.toMeasure := by
  have hb : (π-a)/2 ∈ Ioo 0 π := ⟨half_pos (sub_pos.mpr ha.2),
    by linarith only [ha.1,pi_pos]⟩
  exact (h.inside a _ ha.1 hb (by linarith only [ha.2])).mono (info_mono
    (show tiltSector ((π-a)/2) ⊆ future from fun _ hx => hx.1))

theorem trace_future : AEStronglyMeasurable[info future] X Q.toMeasure :=
  (trace_inside h (show (0:ℝ) ∈ Ico 0 π from ⟨le_rfl,pi_pos⟩)).congr
    (.of_forall fun w => congrArg X (tiltField_zero w))

theorem sweep_future (ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure) :
    AEStronglyMeasurable[info future] (sweep ht (Dyson.reading h)) Q.toMeasure := by
  let L := lpMeas ℝ ℝ (info future) 2 Q.toMeasure
  let F := rotated ht (Dyson.reading h)
  have hc : IsClosed (L : Set (Lp ℝ 2 Q.toMeasure)) := isClosed_aestronglyMeasurable (info_le _)
  have hi : IntegrableOn F (Ioo 0 π) :=
    (rotated_continuous ht _).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hm : ∀ᵐ t ∂volume.restrict (Ioo 0 π), F t ∈ L := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht'
    exact (trace_inside h ⟨ht'.1.le,ht'.2⟩).congr
      (rotated_ae ht (Dyson.reading_ae h) t).symm
  have hn : volume (Ioo 0 π) ≠ 0 := by
    rw [volume_Ioo,sub_zero]
    exact (ENNReal.ofReal_pos.mpr pi_pos).ne'
  have hf := measure_Ioo_lt_top (a := 0) (b := π) (μ := volume)
  have hmem := L.convex.set_average_mem hc hn hf.ne hm hi
  change (∫ t in 0..π, F t) ∈ L
  rw [intervalIntegral.integral_of_le pi_pos.le,integral_Ioc_eq_integral_Ioo,
    ← measure_smul_setAverage F hf.ne]
  exact L.smul_mem _ hmem

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Polar
