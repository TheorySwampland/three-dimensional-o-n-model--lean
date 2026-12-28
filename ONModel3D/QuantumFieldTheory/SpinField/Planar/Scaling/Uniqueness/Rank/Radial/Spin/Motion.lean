module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Spin.Tensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Cube

/-! Spatial motion of an internally symmetric preparation. The color
coefficients and the arity are unchanged. -/

@[expose] public section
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

def move (g : Cube.Element) (t : Test) : Test :=
  ⟨Cube.word g t.a, t.c, t.fixed⟩

theorem move_prepare (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (x : ↥(clusterLaws ν S p)) (g : Cube.Element) (t : Test) :
    Cube.act hν hS hp d x g (prepare d x t) = prepare d x (move g t) := by
  simp only [prepare_eq, map_sum, map_smul, Cube.act_atom]
  rfl

def reduce (t : Test) : Test :=
  ⟨unit_time.word t.a, t.c, t.fixed⟩

theorem step_prepare (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (x : ↥(clusterLaws ν S p)) (t : Test) :
    step d x (prepare d x t) =
      energy (Δ x) t.a.length (Real.exp (-1)) • prepare d x (reduce t) := by
  simp only [prepare_eq, map_sum, map_smul, step_atom d hν hS hp, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Spin
end
