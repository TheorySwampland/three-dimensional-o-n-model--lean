module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Sphere.Scale.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Odd.Detection
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Odd.Limit

/-! Reversing the sampled sites changes the limiting word to its
antipode. The calibrated outer unit is read on this same realization.
Only the single limiting law needs to scale. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Parity

open Critical Filter MeasureTheory NonGaussian Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Visible
open Stress.Insertion.Radial (Word)
open Stress.Insertion.Radial.Mirror (reflect antipode)
open Endpoint (centers outerWidth grows mesh_limit outer pairing)
open Thermal.Dose.Sphere (width grows_width)
open Thermal.Dose.Sphere.Scale (calibrated)
open Uniqueness (Realizes)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {u : ℕ → ℕ} {Q : FieldLaw 2} {Δ : ℝ}

theorem reflected_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : Realizes ν S p u Q) (hs : Scales Q Δ)
    (hu : 0 < line Q 1) (n : ℕ) (x y : Word) :
    let z := calibrated ν S p (Thermal.Dose.Sphere.Scale.axis hu)
    Tendsto (fun i => ∫ σ, reflect (Endpoint.inner z (width h i) y) σ *
      outer z (outerWidth (width h i) n) x σ ∂ν.toMeasure)
      atTop (𝓝 (pairing (normalizedKernel Q) Δ n x (antipode y))) := by
  intro z
  obtain ⟨hl,hg⟩ := Thermal.Dose.Sphere.Scale.calibration hν hS hp h hs
    (Thermal.Dose.Sphere.Scale.axis hu) n
  have ht : 0 < (1/256:ℝ)^n := by positivity
  have ht' : (1/256:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hw := grows_width h
  let N := x.length + y.length
  have hm := (Equator.Magnetic.tendsto hν hS hp
    (a := fun i => inverseWidth (outerWidth (width h i) n))
    (mesh_limit.comp ((grows n).comp hw)) hl (Fin.append x.label y.label)
    (Insertion.Radial.Mirror.joint_distinct x (antipode y) ht ht')
    (x := fun i => Fin.append (centers (outerWidth (width h i) n) ((256:ℝ) • x.outer))
      (-centers (width h i) y.point))
    ((Insertion.Radial.Mirror.joint_positions n x y).comp hw)).const_mul
      ((Thermal.Dose.Sphere.Scale.axis hu).val^N)
  refine ((hg.pow y.length).mul hm).congr fun i => ?_
  refine Eq.trans ?_ (Insertion.Radial.Mirror.raw_pair ν z x y (width h i)
    (outerWidth (width h i) n))
  simp only [z,calibrated,mul_pow,mul_assoc,N]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Parity
