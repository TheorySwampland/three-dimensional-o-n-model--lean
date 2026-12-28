module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector.Coordinate

/-! The Gibbs kernel rotates with the prescribed exterior.
Consequently the two predicted coordinates carry one copy of the
common angle. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Prediction (Probe)
open Stress.Fixed (IsBoundedObservable IsScalarProbe prediction predictionWall gibbsAverage)
open Stress.Fixed.Construction (freeCube prediction_wall wall_dependsOn)
open scoped ComplexConjugate

variable {l m : ℕ} {Y : Probe} {x : Site} {i : Fin 2}

open Stress.Fixed (gibbsAverage_finite)
open NonGaussian.Residence (re_point)
open NonGaussian.Harmonic.Magnetic (im_point)

private theorem rotated (F : Probe) (hf : IsBoundedObservable F)
    (O : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2) (Λ : Finset Site) (σ : SpinConfiguration 2) :
    gibbsAverage Λ F (rotateConfig O σ) = gibbsAverage Λ (F ∘ rotateConfig O) σ := by
  rw [gibbsAverage_finite hf.1,
    gibbsAverage_finite (hf.1.comp (rotateConfig O).continuous.measurable)]
  change finiteExpectation betaChi Λ (O ∘ (fun x => (σ x).val))
    (fun η => F (fillRegion Λ (rotateConfig O σ) η)) = _
  rw [rotate_expectation]
  simp only [rotate_fill, Function.comp_apply]

private theorem rotated_leg (hY : IsScalarProbe Y) (x : Site) (u : Circle) :
    leg Y x 0 ∘ rotateConfig (XY.spinMul u) =
      (fun σ => (u:ℂ).re * leg Y x 0 σ - (u:ℂ).im * leg Y x 1 σ) ∧
    leg Y x 1 ∘ rotateConfig (XY.spinMul u) =
      (fun σ => (u:ℂ).re * leg Y x 1 σ + (u:ℂ).im * leg Y x 0 σ) := by
  have h (σ : SpinConfiguration 2) :
      Y (rotateConfig (XY.spinMul u) σ) = Y σ :=
    hY.orthogonal _ _ _ (fun _ => rfl)
  have hp (σ : SpinConfiguration 2) :
      (XY.point (rotateConfig (XY.spinMul u) σ x) : ℂ) =
        (u:ℂ) * (XY.point (σ x) : ℂ) := by
    rw [← Circle.coe_mul,← XY.point_rotate]
    rfl
  have hr (s : Spin 2) : (XY.point s : ℂ).re = s.val 0 := re_point s
  have hi (s : Spin 2) : (XY.point s : ℂ).im = s.val 1 := im_point s
  constructor
  · funext σ
    have he := congrArg Complex.re (hp σ)
    rw [hr, Complex.mul_re,hr,hi] at he
    simp only [leg,Function.comp_apply,h]
    exact (congrArg (Y σ * ·) he).trans ((mul_sub _ _ _).trans
      (congrArg₂ (· - ·) (mul_left_comm ..) (mul_left_comm ..)))
  · funext σ
    have he := congrArg Complex.im (hp σ)
    rw [hi, Complex.mul_im,hi,hr] at he
    simp only [leg,Function.comp_apply,h]
    exact (congrArg (Y σ * ·) he).trans ((mul_add _ _ _).trans
      (congrArg₂ (· + ·) (mul_left_comm ..) (mul_left_comm ..)))

theorem joint_rotate (hY : IsScalarProbe Y) (x : Site) (m : ℕ) (u : Circle)
    (σ : SpinConfiguration 2) :
    joint Y x m (rotateConfig (XY.spinMul u) σ) = (u:ℂ) * joint Y x m σ := by
  let μ := updateLaw betaChi (box (m-1)) σ
  have h₀ := (leg_bounded hY x 0).integrable μ
  have h₁ := (leg_bounded hY x 1).integrable μ
  obtain ⟨ha,hb⟩ := rotated_leg hY x u
  apply Complex.ext
  · change gibbsAverage (box (m-1)) (leg Y x 0) (rotateConfig (XY.spinMul u) σ) = _
    rw [rotated _ (leg_bounded hY x 0),ha]
    simp only [gibbsAverage,Complex.mul_re,joint,integral_sub (h₀.const_mul _) (h₁.const_mul _),
      integral_const_mul,μ]
  · change gibbsAverage (box (m-1)) (leg Y x 1) (rotateConfig (XY.spinMul u) σ) = _
    rw [rotated _ (leg_bounded hY x 1),hb]
    simp only [gibbsAverage,Complex.mul_im,joint,integral_add (h₁.const_mul _) (h₀.const_mul _),
      integral_const_mul,μ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector
