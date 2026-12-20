module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.Average
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.Displacement
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod

/-! Smearing the displacement kernel with two copies of a compact
window gives a continuous covariance. Stationarity bounds it by the
second moment of the window at the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation

open MeasureTheory QFTInfra.Foundation
open Critical (RealTest)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (shiftProbe shiftProbe_apply)

variable {N : ℕ+} {μ : FieldLaw N} {b : SpinSpace N} {C : Point 2 → ℝ}

theorem smear_eq_integral_averaged (h : Represents μ b C) (hC : LocallyIntegrable C volume)
    (f : RealTest) (hf : HasCompactSupport (⇑f)) (x : Point 2) :
    smear (fieldPair μ b) f x = ∫ z, C z * averaged f f (z - x) := by
  have hg : HasCompactSupport ⇑(shiftProbe x f) := hf.comp_homeomorph (Homeomorph.subRight x)
  have hi := integrable_displacement_prod hC f (shiftProbe x f) hf hg
  refine (h f (shiftProbe x f) hf hg).trans (Eq.trans ?_ ((integral_prod_symm _ hi).trans ?_))
  · simpa only [add_sub_cancel] using!
      (measurePreserving_prod_sub volume volume).integral_comp
        (MeasurableEquiv.shearSubRight (Point 2)).measurableEmbedding
        (fun p => f p.1 * shiftProbe x f (p.1 + p.2) * C p.2)
  · apply integral_congr_ae
    filter_upwards with z
    rw [integral_mul_const,mul_comm,averaged]
    simp only [shiftProbe_apply,add_sub_assoc]

theorem continuous_smear (h : Represents μ b C) (hC : LocallyIntegrable C volume)
    (f : RealTest) (hf : HasCompactSupport (⇑f)) :
    Continuous (smear (fieldPair μ b) f) := by
  let g (z : Point 2) := averaged f f (-z)
  have hc : Continuous g := (continuous_averaged f f hf hf).comp continuous_neg
  have hg : HasCompactSupport g :=
    (compact_averaged f f hf hf).comp_homeomorph (Homeomorph.neg _)
  refine (hg.continuous_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hC hc).congr ?_
  intro x
  rw [convolution_mul,smear_eq_integral_averaged h hC f hf]
  simp only [g,neg_sub]

theorem bounded_smear (hs : Stationary (fieldPair μ b))
    (hi : ∀ (n : ℕ) (g : Fin n → SpinTest N),
      Integrable (fun ω : Field N => ∏ j, ω (g j)) μ.toMeasure) (f : RealTest) :
    ∃ B : ℝ, ∀ x, |smear (fieldPair μ b) f x| ≤ B := by
  refine ⟨fieldPair μ b f f,fun x => ?_⟩
  let u := directionTest b f
  let v := directionTest b (shiftProbe x f)
  have hu := integrable_field_pair hi u u
  have hv := integrable_field_pair hi v v
  calc
    _ ≤ ∫ ω, |ω u * ω v| ∂μ.toMeasure := abs_integral_le_integral_abs
    _ ≤ ∫ ω, (ω u * ω u + ω v * ω v) / 2 ∂μ.toMeasure := by
      refine integral_mono (integrable_field_pair hi u v).abs ((hu.add hv).div_const 2) ?_
      intro ω
      exact abs_le.mpr ⟨by nlinarith [sq_nonneg (ω u + ω v)],
        by nlinarith [sq_nonneg (ω u - ω v)]⟩
    _ = _ := by
      rw [integral_div,integral_add hu hv]
      change (fieldPair μ b f f + fieldPair μ b (shiftProbe x f) (shiftProbe x f)) / 2 = _
      rw [hs x f f,add_self_div_two]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation
end
