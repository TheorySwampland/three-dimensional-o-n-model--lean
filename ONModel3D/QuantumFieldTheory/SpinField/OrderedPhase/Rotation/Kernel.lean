module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.Even
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.Rotate
import Mathlib.MeasureTheory.Group.Prod

/-! Rotation of a displacement kernel gives rotation of the variance.
The displacement map pulls null sets back to null sets, so the kernel
and its rotated representatives can be compared almost everywhere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation

open MeasureTheory QFTInfra.Foundation Critical
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (rotationPointEquiv rotationRealTestCLM_apply)

variable {N : ℕ+} {μ : FieldLaw N} {b : SpinSpace N} {C C' : Point 2 → ℝ}

def Represents (μ : FieldLaw N) (b : SpinSpace N) (C : Point 2 → ℝ) : Prop :=
  ∀ f g : RealTest, HasCompactSupport (⇑f) → HasCompactSupport (⇑g) →
    (∫ ω, ω (directionTest b f) * ω (directionTest b g) ∂μ.toMeasure) =
      ∫ p : Point 2 × Point 2, f p.1 * g p.2 * C (p.2 - p.1)

theorem quasiMeasurePreserving_displacement :
    QuasiMeasurePreserving (fun p : Point 2 × Point 2 => p.2 - p.1) volume volume :=
  Measure.quasiMeasurePreserving_snd.comp
    (measurePreserving_prod_sub volume volume).quasiMeasurePreserving

theorem Represents.congr_ae (h : Represents μ b C) (he : C =ᵐ[volume] C') :
    Represents μ b C' := by
  intro f g hf hg
  rw [h f g hf hg]
  apply integral_congr_ae
  filter_upwards [quasiMeasurePreserving_displacement.ae he] with p hp
  rw [hp]

theorem Represents.rotationalVariance_ae (h : Represents μ b C)
    (hr : ∀ Q : Matrix (Fin 3) (Fin 3) ℝ, Q.transpose * Q = 1 → Q.det = 1 →
      ∀ᵐ x ∂volume, C (Q.mulVec x) = C x) :
    Spectral.RotationalVariance μ b := by
  intro Q hQ hd f hf
  have hrot := Spectral.compact_rotation Q hQ hf
  have hm := Spectral.preserving_rotation Q hQ hd
  have he := (rotationPointEquiv Q hQ).toHomeomorph.measurableEmbedding
  simp only [sq, h _ _ hrot hrot, h f f hf hf]
  refine Eq.trans ?_ ((hm.prod hm).integral_comp (he.prodMap he)
    (fun p : Point 2 × Point 2 => f p.1 * f p.2 * C (p.2 - p.1)))
  apply integral_congr_ae
  filter_upwards [quasiMeasurePreserving_displacement.ae (hr Q hQ hd)] with p hp
  simp only [rotationRealTestCLM_apply, Prod.map_fst, Prod.map_snd, ← Matrix.mulVec_sub, hp]

theorem Represents.rotationalVariance (h : Represents μ b C)
    (hr : ∀ Q : Matrix (Fin 3) (Fin 3) ℝ, Q.transpose * Q = 1 → Q.det = 1 →
      ∀ x, C (Q.mulVec x) = C x) :
    Spectral.RotationalVariance μ b :=
  h.rotationalVariance_ae fun Q hQ hd => Filter.Eventually.of_forall (hr Q hQ hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation
end
