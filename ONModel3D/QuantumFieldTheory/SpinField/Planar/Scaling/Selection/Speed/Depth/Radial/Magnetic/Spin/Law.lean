module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin.Law.Characteristic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Normalize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Cluster
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Ratio
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Standard
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward.Order

/-! The shared probe normalization and spin reflection remove the scalar ambiguity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin

open Critical MeasureTheory NonGaussian
open Equator.Rigid (normalizedLaw line Growth cluster_orthogonal)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q Q' : FieldLaw 2}

/-- Once the first axis gain is nonzero, the common probe variance
reduces the relative scalar to one of the two spin signs. -/
theorem law_of_gain (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (hQ' : Q' ∈ clusterLaws ν S p)
    (hg : (Real.sqrt (line Q 1))⁻¹ ≠ 0) {c : ℝ}
    (h : CharacteristicScale (normalizedLaw Q) (normalizedLaw Q') c) : Q = Q' := by
  let a := (Real.sqrt (line Q 1))⁻¹
  let b := (Real.sqrt (line Q' 1))⁻¹
  have hscaled : Q.map (fun ω => a • ω) = Q'.map (fun ω => (c * b) • ω) := by
    simpa only [normalizedLaw, map_smul_map_smul, a, b] using scaled_law h
  have hinv := congrArg (fun μ : FieldLaw 2 => μ.map (fun ω => a⁻¹ • ω)) hscaled
  rw [map_smul_map_smul, map_smul_map_smul, inv_mul_cancel₀ hg] at hinv
  have hone (ρ : FieldLaw 2) : ρ.map (fun ω => (1 : ℝ) • ω) = ρ := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    simp only [one_smul]
    exact Measure.map_id
  rw [hone] at hinv
  let d := a⁻¹ * (c * b)
  have he : d ^ 2 = 1 := by
    have h₁ := (cluster_unit hν hS hp hQ).2
    have h₂ := (cluster_unit hν hS hp hQ').2
    rw [hinv, second_map_smul, h₂, mul_one] at h₁
    exact h₁
  rcases eq_or_eq_neg_of_sq_eq_sq d 1 (by simpa only [one_pow] using he) with hd | hd
  · rw [show Q = Q'.map (fun ω => d • ω) from hinv, hd, hone]
  · rw [show Q = Q'.map (fun ω => d • ω) from hinv, hd]
    exact ConformalFieldTheory.Ward.reflection (cluster_orthogonal hν hS hQ')

/-- Compact two-component characteristic readings identify the actual cluster,
including when the proposed scalar is zero. -/
theorem law (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (hQ' : Q' ∈ clusterLaws ν S p) {c : ℝ}
    (h : CharacteristicScale (normalizedLaw Q) (normalizedLaw Q') c) : Q = Q' := by
  obtain ⟨_, hu⟩ := Growth.of_twist hν Current.bounded_twist
  exact law_of_gain hν hS hp hQ hQ'
    (inv_ne_zero (Real.sqrt_pos.mpr (hu.unit hν hS hp hQ)).ne') h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin
end
