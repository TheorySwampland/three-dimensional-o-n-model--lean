module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Expand
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Visitor.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Sphere.Grid

/-!
# The cost of a fixed stress polarization at small positive width

The shell estimate for unit symmetric tests is transferred by scalar
homogeneity. A positive radius is fixed before the width, and the
integer wall may be rounded on the mesh.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact.Gram

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff
open Shell.Visitor (labels points sites physical)
open Insertion.Radial (Index dir)
open QFTInfra.LatticeMaximalCorrelation (axisReflection Normal)
open Sphere (planeMirror level)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B ρ d t : ℝ}
    {m : ℕ} {y : Config 2 m} {x : Point 2} {A : Tensor} {L : Set (Point 2)}

def width (t : ℝ) (j : ℕ) : ℕ+ := Shell.Visitor.width t (mesh j)

theorem estimate (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (B : ℝ) (hA : A.IsSymm) (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ j in atTop,
      (width t j).val ≤ ⌊d * j⌋₊ ∧
      prediction (physical Δ B z (mesh j) (width t j) A) ⌊d * j⌋₊ ≤ C := by
  obtain ⟨D, hD⟩ := (Set.finite_range (fun i : Fin 3 × Fin 3 => |A i.1 i.2|)).bddAbove
  let E := max 1 D
  have hE : 0 < E := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hU : Shell.Visitor.UnitTest (E⁻¹ • A) := by
    refine ⟨?_, fun i j => ?_⟩
    · rw [Matrix.IsSymm, Matrix.transpose_smul, hA.eq]
    rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hE),
      inv_mul_le_iff₀ hE, mul_one]
    exact (hD (Set.mem_range_self (i, j))).trans (le_max_right _ _)
  obtain ⟨C,hC,hq⟩ := Shell.Visitor.fixed_moving hν hS h ht B mesh_vanishing
  refine ⟨E * (C * d ^ (-(3:ℝ))), by positivity, ?_⟩
  filter_upwards [hq d hd, Ioo_mem_nhdsGT hd] with t ht' hu
  have he := PointSource.fraction_limit tendsto_id hd
  have hs := Shell.Visitor.spread_tendsto mesh_vanishing hu.1
  filter_upwards [ht', he.eventually_const_le (half_lt_self hd),
    he.eventually_le_const (lt_add_one d), hs.eventually_lt he hu.2] with j hj hlo hhi hle
  refine ⟨Nat.cast_le.mp (le_of_mul_le_mul_left hle.le (mesh j).property), ?_⟩
  have hmul : physical Δ B z (mesh j) (width t j) A =
      E • physical Δ B z (mesh j) (width t j) (E⁻¹ • A) := by
    funext σ
    simp only [physical, stress, weight_smul, Pi.smul_apply, smul_eq_mul,
      mul_assoc, ← Finset.mul_sum]
    field_simp
  rw [hmul, prediction_smul, abs_of_pos hE]
  exact mul_le_mul_of_nonneg_left (hj _ hlo hhi _ hU) hE.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact.Gram
end
