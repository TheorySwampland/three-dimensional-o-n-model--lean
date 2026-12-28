module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Spin.Contract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Spin.Covariance

/-! The spin tensor prepares an invariant vector for the actual
radial magnetic inner product. -/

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

theorem atom_covariant (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (x : ↥(clusterLaws ν S p)) (a b : Word)
    (U : Frame) (i : Color a.length) (j : Color b.length) :
    ⟪atom d x (recolor a i),atom d x (recolor b j)⟫_ℝ =
      ∑ k, ∑ l, coefficient U i k * coefficient U j l *
        ⟪atom d x (recolor a k),atom d x (recolor b l)⟫_ℝ := by
  obtain ⟨_,hu⟩ := (realizes_iff hν hS hp).mp x.property
  have hc := Dose.Sphere.conformal (d x) hν hS hp hu
  simp only [atom,inner_vector hc, pairing,spin,magneticExtension_spin,recolor]
  have h := kernel_covariant hν hS hp d x U i j (a.joint_distinct b)
  refine (congrArg ((a.scale (Δ x))⁻¹ * ·) h).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => mul_left_comm _ _ _

theorem prepare_mem (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (x : ↥(clusterLaws ν S p)) (t : Test) :
    prepare d x t ∈ fixed d x := by
  intro a U i
  simp only [read,prepare_eq,inner_sum,real_inner_smul_right]
  exact t.fixed.contract _ (atom_covariant d hν hS hp x a t.a) U i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Spin
end
