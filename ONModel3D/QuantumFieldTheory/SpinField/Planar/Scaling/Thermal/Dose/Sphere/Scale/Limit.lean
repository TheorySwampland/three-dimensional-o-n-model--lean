module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Sphere.Scale.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit.Mesh
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Endpoint.Limit

/-! At radius 256 to the power n, the single fixed dilation
formula already returns the probe law and its magnetic multiplier.
No temperature coordinate is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Sphere.Scale

open Critical Filter MeasureTheory NonGaussian Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Visible
open Stress.Insertion.Radial (Word energy)
open Endpoint (raw centers steps steps_upper steps_limit steps_pos Represents Layout
  outerWidth grows mesh_limit outer pairing)
open NonGaussian.Threshold (boxDensity)
open Equator.Rigid (line normalizedKernel)
open Uniqueness (Realizes)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {f : RealTest} {u : ℕ → ℕ} {Q : FieldLaw 2} {Δ t : ℝ}
    {m : ℕ} {y : Config 2 m} {z : Spacing → Spacing}

open Equator.Orbit

def axis (hu : 0 < line Q 1) : Spacing :=
  ⟨(Real.sqrt (line Q 1))⁻¹,inv_pos.mpr (Real.sqrt_pos.mpr hu)⟩

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (h : Realizes ν S f u Q) (hs : Scales Q Δ)
include hν hS hf h hs

theorem calibration (c : Spacing) (n : ℕ) :
    let r := fun i => inverseWidth (width h i)
    let b := fun i => inverseWidth (outerWidth (width h i) n)
    Tendsto (fun i => law ν S (probeUnit ν S f) (b i)) atTop (𝓝 Q) ∧
    Tendsto (fun i => (calibrated ν S f c (r i)).val / (calibrated ν S f c (b i)).val)
      atTop (𝓝 (((1/256:ℝ)^n)^Δ)) := by
  intro r b
  let t : Spacing := ⟨(1/256:ℝ)^n,pow_pos (by norm_num) _⟩
  have hm : Vanishing r := mesh_limit.comp (grows_width h)
  have hb : Vanishing b := mesh_limit.comp ((grows n).comp (grows_width h))
  have he (i) : Dilation.mesh t (r i) = b i := Subtype.ext (Endpoint.outer_mesh _ _).symm
  obtain ⟨ha,ht⟩ := fixed_mesh hν hS hf hm h.limit.1 t
  rw [act_eq_of_scales hν hS hf h.cluster hs] at ha
  rw [gain_eq_rpow hν hS hf h.cluster hs] at ht
  simp only [he] at ha ht
  refine ⟨ha,ht.congr' ?_⟩
  filter_upwards [(Ratio.tendsto_atBot_of_vanishing hm).eventually (probe_pos hν hS hf),
    (Ratio.tendsto_atBot_of_vanishing hb).eventually (probe_pos hν hS hf)] with i hi hi'
  simp only [calibrated,probeUnit,dite_eq_left hi,dite_eq_left hi',
    mul_div_mul_left _ _ c.property.ne',inv_div_inv]

theorem pairing_limit (hu : 0 < line Q 1) (n : ℕ) (x y : Word) :
    let z := calibrated ν S f (axis hu)
    Tendsto (fun i => ∫ σ, Endpoint.inner z (width h i) y σ *
      outer z (outerWidth (width h i) n) x σ ∂ν.toMeasure)
      atTop (𝓝 (pairing (normalizedKernel Q) Δ n x y)) := by
  intro z
  obtain ⟨hl,hg⟩ := calibration hν hS hf h hs (axis hu) n
  have ht : 0 < (1/256:ℝ)^n := by positivity
  have ht' : (1/256:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hw := grows_width h
  let N := x.length + y.length
  have hm := (Equator.Magnetic.tendsto hν hS hf
    (a := fun i => inverseWidth (outerWidth (width h i) n))
    (mesh_limit.comp ((grows n).comp hw)) hl (Fin.append x.label y.label)
    (Endpoint.joint_distinct x y ht ht')
    (x := fun i => Fin.append (centers (outerWidth (width h i) n) ((256:ℝ) • x.outer))
      (centers (width h i) y.point)) ((Endpoint.joint_positions n x y).comp hw)).const_mul
        ((axis hu).val^N)
  refine ((hg.pow y.length).mul hm).congr fun i => ?_
  refine Eq.trans ?_ (Endpoint.raw_pair ν z x y (width h i) (outerWidth (width h i) n))
  simp only [z,calibrated,mul_pow,mul_assoc,N]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Sphere.Scale
end
