module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Spin.Tensor

/-! A coefficient tensor of an invariant state is itself an admissible
test. The resulting pairing is a sum of squares. -/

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

theorem fixed_closed (x : ↥(clusterLaws ν S p)) : IsClosed (fixed d x : Set (H d x)) := by
  change IsClosed {v | ∀ a, Invariant (read d x v a)}
  simp only [Invariant, Set.ofPred_forall]
  refine isClosed_iInter fun a => isClosed_iInter fun U =>
    isClosed_iInter fun i => isClosed_eq ?_ ?_
  · exact continuous_const.inner continuous_id
  · exact continuous_finsetSum _ fun j _ =>
      continuous_const.mul (continuous_const.inner continuous_id)

theorem read_prepare (x : ↥(clusterLaws ν S p)) (t : Test) (v : H d x) :
    ⟪prepare d x t,v⟫_ℝ = ∑ i, t.c i * read d x v t.a i := by
  rw [prepare_eq, sum_inner]
  simp only [read,real_inner_smul_left]

theorem separated (x : ↥(clusterLaws ν S p)) {v : H d x} (hv : v ∈ fixed d x)
    (hz : ∀ t, ⟪prepare d x t,v⟫_ℝ = 0) : v = 0 := by
  apply inner_vector_ext
  intro a
  rw [inner_zero_left, real_inner_comm]
  let t : Test := ⟨a,read d x v a,hv a⟩
  have h := hz t
  rw [read_prepare] at h
  have h' : ∑ i, read d x v a i * read d x v a i = 0 := h
  have e := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (read d x v a i))).mp
    h' a.label (Finset.mem_univ _)
  exact mul_self_eq_zero.mp e

theorem detects_fixed (x : ↥(clusterLaws ν S p)) (r : ℝ) :
    Cut.Detects (step d x) r (fixed d x) (prepare d x) :=
  fun _ hv => separated d x hv.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Spin
end
