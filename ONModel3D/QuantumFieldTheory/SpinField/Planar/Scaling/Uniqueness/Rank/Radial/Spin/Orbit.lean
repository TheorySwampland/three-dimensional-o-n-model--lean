module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Spin.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Spin.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Spin.Detection

/-! Closure under radial heat and limits of internally invariant
preparations. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Spin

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

open Submodule

theorem orbit_mem (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (x : ↥(clusterLaws ν S p)) (n : ℕ) (t : Test) :
    (step d x ^ n) (prepare d x t) ∈ fixed d x := by
  induction n generalizing t with
  | zero => simpa only [pow_zero,one_apply_eq_self] using prepare_mem d hν hS hp x t
  | succ n ih =>
    rw [pow_succ]
    change (step d x ^ n) (step d x (prepare d x t)) ∈ _
    rw [step_prepare d hν hS hp,map_smul]
    exact (fixed d x).smul_mem _ (ih _)

theorem cyclic_le (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (x : ↥(clusterLaws ν S p)) :
    Cut.cyclic (step d x) (prepare d x) ≤ fixed d x := by
  refine topologicalClosure_minimal _ (span_le.mpr ?_) (fixed_closed d x)
  rintro _ ⟨⟨n,t⟩,rfl⟩
  exact orbit_mem d hν hS hp x n t

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Spin
end
