module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection.Model

/-! # Finite real words underlying the symmetric preparations -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection

open Critical MeasureTheory Set Module Filter
open NonGaussian (betaChi)
open Thermal
open Thermal.Crossing (Spectrum)
open Selection.Threshold Selection.Threshold.Transport
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Δ : ↥(clusterLaws ν S p) → ℝ}
    {σ : ↥(clusterLaws ν S p) → Spectrum}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (d : ∀ x : ↥(clusterLaws ν S p), Bond.Radial x.val (Δ x) (σ x))
    (x : ↥(clusterLaws ν S p))

open Stress.Insertion.Radial (Raw Word lin energy)
open Stress (magneticExtension)

def averaged (t : Spin.Test) : Raw :=
  (48 : ℝ)⁻¹ • ∑ g : Cube.Element, (Spin.move g t).raw

def words (c : Spin.Test →₀ ℝ) : Raw :=
  c.sum fun t a => a • averaged t

theorem combo_eq (c : Spin.Test →₀ ℝ) :
    combine (template d x) c = lin (atom d x) (words c) := by
  simp only [combine,template,Cube.averaged,Spin.prepare,words,averaged,Finsupp.sum,map_sum,map_smul]

def shifted : ℕ → Word → Word
  | 0, a => a
  | n+1, a => unit_time.word (shifted n a)

theorem shifted_length (n : ℕ) (a : Word) : (shifted n a).length = a.length := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

include hν hS hp in
theorem heat_atom (n : ℕ) (a : Word) :
    (step d x ^ n) (atom d x a) =
      (energy (Δ x) a.length (Real.exp (-1))) ^ n • atom d x (shifted n a) := by
  induction n with
  | zero => simp [shifted]
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,ih,map_smul,step_atom d hν hS hp,shifted_length,
      smul_smul,pow_succ,shifted]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection
end
