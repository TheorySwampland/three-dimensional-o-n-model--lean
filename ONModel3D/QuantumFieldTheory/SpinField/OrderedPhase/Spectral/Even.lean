module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.Continuum
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.Translate
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.Rotate
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.Cosine

/-! An even density represents the variance of every real test.
Translating a single window then determines its finite weighted
spectral measure by the real part of its characteristic function. -/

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

variable {N : ℕ+} {μ : FieldLaw N} {b : SpinSpace N} {a : ℝ} {u v : Point 2 → ℝ}

def symmetrize (u : Point 2 → ℝ) (q : Point 2) : ℝ := (u q + u (-q))/2

theorem symmetrize_neg (u : Point 2 → ℝ) (q : Point 2) :
    symmetrize u (-q) = symmetrize u q := by
  rw [symmetrize,neg_neg,add_comm]
  rfl

theorem ContinuumSpectrum.symm (h : ContinuumSpectrum μ b a u) :
    ContinuumSpectrum μ b a (symmetrize u) := by
  have hn := Measure.measurePreserving_neg (volume : Measure (Point 2))
  refine ⟨h.nonnegative, ((h.measurable.add (h.measurable.comp_quasiMeasurePreserving
    hn.quasiMeasurePreserving)).mul_const ((2:ℝ)⁻¹) |>.congr ?_), ?_, ?_⟩
  · exact Eventually.of_forall fun q => (div_eq_mul_inv _ _).symm
  · filter_upwards [h.bound,hn.quasiMeasurePreserving.ae h.bound] with q hq hr
    have he : oneNorm (-q) = oneNorm q := by simp [oneNorm]
    rw [he,norm_neg] at hr
    rw [symmetrize]
    constructor <;> linarith [hq.1,hq.2,hr.1,hr.2]
  · intro f hf
    let g (q : Point 2) := u q * ‖windowTransform f q‖^2
    have hg : Integrable g := h.integrable f hf
    rw [h.variance f hf]
    have he (q : Point 2) :
        symmetrize u q * ‖windowTransform f q‖^2 = (g q + g (-q))/2 := by
      simp only [g,symmetrize,norm_windowTransform_neg]
      ring
    simp_rw [he]
    have hgn : Integrable (fun q : Point 2 => g (-q)) := hn.integrable_comp_of_integrable hg
    rw [integral_div,integral_add hg hgn,
      integral_neg_eq_self g volume]
    change (∫ q, g q) = _
    ring

def RotationalVariance (μ : FieldLaw N) (b : SpinSpace N) : Prop :=
  ∀ (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.transpose * Q = 1), Q.det = 1 →
    ∀ f : RealTest, HasCompactSupport (⇑f) →
      (∫ ω, (ω (directionTest b (rotationRealTestCLM Q hQ f)))^2 ∂μ.toMeasure) =
        ∫ ω, (ω (directionTest b f))^2 ∂μ.toMeasure

theorem ae_eq_window_density
    (hi : ∀ f : RealTest, HasCompactSupport (⇑f) →
      Integrable (fun q => u q * ‖windowTransform f q‖^2))
    (hi' : ∀ f : RealTest, HasCompactSupport (⇑f) →
      Integrable (fun q => v q * ‖windowTransform f q‖^2))
    (hp : 0 ≤ᵐ[volume] u) (hp' : 0 ≤ᵐ[volume] v)
    (hu : ∀ q, u (-q) = u q) (hv : ∀ q, v (-q) = v q)
    (he : ∀ f : RealTest, HasCompactSupport (⇑f) →
      (∫ q, u q * ‖windowTransform f q‖^2) = ∫ q, v q * ‖windowTransform f q‖^2)
    (f : RealTest) (hf : HasCompactSupport (⇑f)) :
    (fun q => u q * ‖windowTransform f q‖^2) =ᵐ[volume]
      (fun q => v q * ‖windowTransform f q‖^2) := by
  refine ae_eq_of_cosine (hi f hf) (hi' f hf) ?_ ?_ ?_ ?_
    (cosine_eq_of_integral_window_eq hi hi' he f hf)
  · exact hp.mono fun _ hq => mul_nonneg hq (sq_nonneg _)
  · exact hp'.mono fun _ hq => mul_nonneg hq (sq_nonneg _)
  · exact Eventually.of_forall fun q => by rw [hu,norm_windowTransform_neg]
  · exact Eventually.of_forall fun q => by rw [hv,norm_windowTransform_neg]

end Spectral

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
