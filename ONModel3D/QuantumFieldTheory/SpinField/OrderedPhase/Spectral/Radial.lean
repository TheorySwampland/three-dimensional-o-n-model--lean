module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.Even
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.Cone

/-! Rotation of the field variance suffices to determine the even part
of the spectrum. Only countably many windows are used, and no value is
prescribed on a coordinate axis. -/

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

open ConstructiveQFT.Model.Ising3D.ScalingLimit (rotationRealTestCLM)

variable {N : ℕ+} {μ : FieldLaw N} {b : SpinSpace N} {a : ℝ} {u : Point 2 → ℝ}

theorem ContinuumSpectrum.rotation (h : ContinuumSpectrum μ b a u)
    (he : ∀ q, u (-q) = u q) (hr : RotationalVariance μ b)
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.transpose * Q = 1) (hd : Q.det = 1) :
    ∀ᵐ q ∂volume, u (Q.mulVec q) = u q := by
  let v (q : Point 2) := u (Q.mulVec q)
  have hi (f : RealTest) (hf : HasCompactSupport (⇑f)) :
      Integrable (fun q => v q * ‖windowTransform f q‖^2) :=
    (integrable_rotation_density_iff Q hQ hd u f).mpr
      (h.integrable _ (compact_rotation _ _ hf))
  have hv : 0 ≤ᵐ[volume] v :=
    (preserving_rotation Q hQ hd).quasiMeasurePreserving.ae h.nonneg
  have he' (q : Point 2) : v (-q) = v q := by
    simp only [v,Matrix.mulVec_neg,he]
  have hh (f : RealTest) (hf : HasCompactSupport (⇑f)) :
      (∫ q, v q * ‖windowTransform f q‖^2) = ∫ q, u q * ‖windowTransform f q‖^2 := by
    unfold v
    rw [integral_rotation_density Q hQ hd u f,← h.variance _ (compact_rotation _ _ hf),
      ← h.variance f hf]
    exact hr _ _ (by rw [Matrix.det_transpose,hd]) f hf
  obtain ⟨f,hf,hcover⟩ := exists_window_cover
  have hem (n : ℕ) := ae_eq_window_density hi h.integrable hv h.nonneg he' he hh (f n) (hf n)
  filter_upwards [ae_all_iff.mpr hem] with q hq
  obtain ⟨n,hn⟩ := hcover q
  exact mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn)) (hq n)

theorem ContinuumSpectrum.symm_eq (h : ContinuumSpectrum μ b a u)
    (hr : RotationalVariance μ b) :
    ∀ᵐ q ∂volume, symmetrize u q = a / (∑ i, (q i)^2) :=
  ae_eq_inverse_square h.symm.bound (h.symm.rotation (symmetrize_neg u) hr)

theorem ContinuumSpectrum.variance_radial (h : ContinuumSpectrum μ b a u)
    (hr : RotationalVariance μ b) (f : RealTest) (hf : HasCompactSupport (⇑f)) :
    (∫ ω, (ω (directionTest b f))^2 ∂μ.toMeasure) =
      a * ∫ q : Point 2, (1 / (∑ i, (q i)^2)) * ‖windowTransform f q‖^2 := by
  rw [h.symm.variance f hf,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [h.symm_eq hr] with q hq
  rw [hq,← mul_assoc,← mul_div_assoc,mul_one]

end Spectral

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
