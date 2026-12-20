module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.SharpProfile
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.Bochner
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.Center

/-! Normalize the centered reading only when its variance is positive.
The resulting spectral profile includes the variance and the angular
Lebesgue normalization for every direction, also at zero variance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

namespace Spectral

open Critical
open UnitAddTorus
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (HankelPositive)

variable {G : Site → ℝ} {w : Point 2 → ℝ} {A : ℝ → ℝ} {c : ℝ}
  {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem Spectrum.scale (h : Spectrum G w) (hc : 0 ≤ c) :
    Spectrum (fun z => c * G z) (fun p => c * w p) := by
  refine ⟨h.integrable.const_mul c, ?_, ?_⟩
  · filter_upwards [h.nonneg] with p hp
    exact mul_nonneg hc hp
  · intro z
    simp only [h.coefficient z, mul_assoc, integral_const_mul]

theorem SharpProfile.scale (h : SharpProfile w A) (hc : 0 ≤ c) :
    SharpProfile (fun p => c * w p) (fun t => c * A t) := by
  refine ⟨⟨fun t ht => mul_nonneg hc (h.axial.nonneg t ht),
    fun _ hu _ hv huv => mul_le_mul_of_nonneg_left (h.axial.decreasing hu hv huv) hc,
    ?_, ?_, ?_⟩, fun p hp => by rw [h.supported p hp, mul_zero], ?_⟩
  · intro u hu v hv huv
    simpa only [mul_left_comm c] using mul_le_mul_of_nonneg_left (h.axial.weighted hu hv huv) hc
  · filter_upwards [h.axial.upper] with p hp ht
    exact mul_le_mul_of_nonneg_left (hp ht) hc
  · filter_upwards [h.axial.lower] with p hp ht ht'
    rw [mul_left_comm (4:ℝ)]
    exact mul_le_mul_of_nonneg_left (hp ht ht') hc
  · filter_upwards [h.lower] with p hp ht
    rw [mul_left_comm (2:ℝ), ← mul_sub]
    exact mul_le_mul_of_nonneg_left (hp ht) hc

theorem spectrum_zero : Spectrum 0 0 := by
  exact ⟨integrable_zero _ _ _, Eventually.of_forall (fun _ => le_rfl), fun z => by simp⟩

theorem sharpProfile_zero : SharpProfile 0 0 := by
  refine ⟨⟨fun _ _ => le_rfl, fun _ _ _ _ _ => le_rfl,
    fun _ _ _ _ _ => by simp, ?_, ?_⟩, fun _ _ => rfl, ?_⟩ <;>
      exact Eventually.of_forall fun _ => by simp

theorem exists_spectrum_normalized (hr : IsReflectionPositiveState ν.toMeasure)
    {B : C(Spin N,ℝ)} (ha : Normalized ν B) :
    ∃ w A, Spectrum (corr ν B) w ∧ SharpProfile w A := by
  obtain ⟨ρ,hρ,_⟩ := exists_unique_spectral_measure hr.stationary ha
  have hi := regularInput_of_reflection hr ha hρ
  obtain ⟨A,hA⟩ := hi.exists_sharpProfile
  exact ⟨_,A,hρ.spectrum hi.absolutelyContinuous,hA⟩

theorem exists_spectrum_probe (hr : IsReflectionPositiveState ν.toMeasure) (b : SpinSpace N) :
    ∃ w A, Spectrum (corr ν (probe ν b)) w ∧ SharpProfile w A := by
  rcases (mass_nonneg ν b).eq_or_lt with h | h
  · rw [corr_probe_zero h.symm]
    exact ⟨_,_,spectrum_zero,sharpProfile_zero⟩
  · obtain ⟨w,A,hS,hA⟩ := exists_spectrum_normalized hr (normalized_unitProbe h)
    rw [corr_probe_eq h]
    exact ⟨_,_,hS.scale h.le,hA.scale h.le⟩

end Spectral

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
