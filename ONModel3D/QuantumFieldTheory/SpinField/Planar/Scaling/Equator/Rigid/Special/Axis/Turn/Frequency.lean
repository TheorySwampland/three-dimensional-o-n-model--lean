module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Turn.Phase
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum.Cone
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Carry the affine boost phase onto the spectral variables and preserve their measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Turn

open Critical.Rotation (EnergyPoint Plane)
open NonGaussian.Harmonic
open MeasureTheory Real QFTInfra.Foundation

/-- Positive rotation in the two spatial coordinates. -/
def spin (θ : ℝ) : Plane ≃ₗᵢ[ℝ] Plane :=
  Critical.planeRotation (N := 2) (i := 0) (j := 1) (by decide) (-θ)

theorem spin_zero (θ : ℝ) (y : Plane) :
    spin θ y 0 = y 0 * cos θ - y 1 * sin θ := by
  calc
    spin θ y 0 = cos (-θ) * y 0 + sin (-θ) * y 1 :=
      Critical.planeRotation_first (N := 2) (i := 0) (j := 1) (by decide) (-θ) y
    _ = _ := by rw [cos_neg,sin_neg]; ring

theorem spin_one (θ : ℝ) (y : Plane) :
    spin θ y 1 = y 0 * sin θ + y 1 * cos θ := by
  calc
    spin θ y 1 = cos (-θ) * y 1 - sin (-θ) * y 0 :=
      Critical.planeRotation_second (N := 2) (i := 0) (j := 1) (by decide) (-θ) y
    _ = _ := by rw [cos_neg,sin_neg]; ring

theorem spin_symm_apply (θ : ℝ) (y : Plane) : (spin θ).symm y = spin (-θ) y := by
  apply (spin θ).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  ext i
  fin_cases i
  · change y 0 = spin θ (spin (-θ) y) 0
    simp only [spin_zero,spin_one,cos_neg,sin_neg]
    linear_combination -y 0 * sin_sq_add_cos_sq θ
  · change y 1 = spin θ (spin (-θ) y) 1
    simp only [spin_zero,spin_one,cos_neg,sin_neg]
    linear_combination -y 1 * sin_sq_add_cos_sq θ

/-- Read the frequencies in the frame of the boost. -/
def pull (θ : ℝ) : EnergyPoint → EnergyPoint := Spectrum.rotate (spin θ).symm

/-- Read the boosted frequencies in the original spatial coordinates. -/
def push (θ : ℝ) : EnergyPoint → EnergyPoint := Spectrum.rotate (spin θ)

/-- The phase due to the change of first null origin. -/
def null (t : ℝ) (z : EnergyPoint) : ℝ := t/2 * (z.1 - z.2 0)

@[simp] theorem pull_push (θ : ℝ) (z : EnergyPoint) : pull θ (push θ z) = z :=
  Prod.ext rfl ((spin θ).symm_apply_apply z.2)

@[simp] theorem push_pull (θ : ℝ) (z : EnergyPoint) : push θ (pull θ z) = z :=
  Prod.ext rfl ((spin θ).apply_symm_apply z.2)

private theorem boost_zero (s : ℝ) (z : EnergyPoint) :
    (Spectrum.boost 0 s z).2 0 = sinh s * z.1 + cosh s * z.2 0 := by
  simp only [Spectrum.boost,PiLp.add_apply,PiLp.smul_apply,Spectrum.basis_self,smul_eq_mul,mul_one]
  ring

private theorem boost_one (s : ℝ) (z : EnergyPoint) :
    (Spectrum.boost 0 s z).2 1 = z.2 1 := by
  simp [Spectrum.boost,Spectrum.basis,PiLp.add_apply,PiLp.smul_apply]

/-- The affine phase is the boosted linear phase with the two null translations. -/
theorem phase_frequency (θ t s : ℝ) (p : ℝ × Plane) (z : EnergyPoint) :
    phase θ t s p z = null t (pull θ z) + null (-t) (Spectrum.boost 0 s (pull θ z)) +
      origin p (push θ (Spectrum.boost 0 s (pull θ z))) := by
  have he (q : EnergyPoint) : (Spectrum.boost 0 s q).1 = cosh s * q.1 + sinh s * q.2 0 := rfl
  simp only [phase,coordinates,null,origin,push,Spectrum.rotate,spin_zero,spin_one,
    he,boost_zero,boost_one,pull,spin_symm_apply,cos_neg,sin_neg]
  linear_combination -(p.2 0 * z.2 0 + p.2 1 * z.2 1) * sin_sq_add_cos_sq θ

variable {G : Point 2 → ℝ} {σ : Measure EnergyPoint}

theorem pull_preserving (h : Spectrum.Law G σ) (hr : Spectrum.Radial G) (θ : ℝ) :
    MeasurePreserving (pull θ) σ σ :=
  ⟨(Spectrum.continuous_rotate (spin θ).symm).measurable,h.rotate_eq hr (spin θ).symm⟩

theorem push_preserving (h : Spectrum.Law G σ) (hr : Spectrum.Radial G) (θ : ℝ) :
    MeasurePreserving (push θ) σ σ :=
  ⟨(Spectrum.continuous_rotate (spin θ)).measurable,h.rotate_eq hr (spin θ)⟩

theorem boost_preserving (h : Spectrum.Law G σ) (hr : Spectrum.Radial G) (s : ℝ) :
    MeasurePreserving (Spectrum.boost 0 s) σ σ :=
  ⟨(Spectrum.continuous_boost 0 s).measurable,h.boost_eq hr 0 s⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Turn
end
