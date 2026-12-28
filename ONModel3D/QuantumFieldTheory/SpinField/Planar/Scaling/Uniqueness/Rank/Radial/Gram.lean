module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Kernel

/-! Continuous matrix elements of all integer heat powers at arbitrary
finite magnetic preparations. The coefficients are allowed to vary
continuously with the law. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial

open Critical MeasureTheory
open NonGaussian (betaChi)
open Thermal
open Thermal.Crossing (Spectrum)
open Selection.Threshold Selection.Threshold.Transport
open Stress Stress.Insertion.Radial
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {hS : IsRawField S}
    {Δ : ↥(clusterLaws ν S p) → ℝ} {σ : ↥(clusterLaws ν S p) → Spectrum}
    (d : ∀ x : ↥(clusterLaws ν S p), Bond.Radial x.val (Δ x) (σ x))

theorem gram_atom (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (n : ℕ) (a b : Word) :
    Continuous (fun x => ⟪(step d x ^ n) (atom d x a),atom d x b⟫_ℝ) := by
  obtain ⟨w,c,hc,hw⟩ := iterate_atom d hν hS hp (dimension_continuous hν hS hp d) n a
  refine (hc.mul (inner_vector_continuous hν hS hp d w b)).congr fun x => ?_
  rw [hw,real_inner_smul_left]
  rfl

theorem gram_combine (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (n : ℕ) {ι κ : Type} [Fintype ι] [Fintype κ]
    (a : ι → Word) (b : κ → Word) {c : ↥(clusterLaws ν S p) → ι → ℝ}
    {e : ↥(clusterLaws ν S p) → κ → ℝ} (hc : Continuous c) (he : Continuous e) :
    Continuous (fun x => ⟪(step d x ^ n) (combine a (c x) (atom d x)),
      combine b (e x) (atom d x)⟫_ℝ) := by
  simp only [combine, map_sum, map_smul, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right]
  refine continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun i _ => ?_
  exact ((continuous_apply j).comp he).mul
    (((continuous_apply i).comp hc).mul (gram_atom d hν hS hp n (a i) (b j)))

theorem gram (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (n : ℕ) (a b : Raw) :
    Continuous (fun x => ⟪(step d x ^ n) (lin (atom d x) a),lin (atom d x) b⟫_ℝ) := by
  simp only [lin_combine]
  exact gram_combine d hν hS hp n _ _ continuous_const continuous_const

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial
end
