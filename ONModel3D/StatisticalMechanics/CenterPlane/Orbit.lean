module

public import ONModel3D.StatisticalMechanics.CenterPlane.Front
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Topology.Compactness.LocallyFinite
import Mathlib.Topology.PartitionOfUnity

/-! Uniform approximation by deterministic rotations, as in center-plane/short.md,
line 68 and center-plane/diamond.md, lines 22–26. The partition weights depend
only on the input spin, while the error is uniform in both spins. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterPlane

open PhaseDiagram
open scoped InnerProductSpace

variable {N : ℕ+}

theorem exists_orbit_approximation (β : ℝ) (v : Spin N) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset (Rot N)) (w : Rot N → C(Spin N, ℝ)), ∀ x y : Spin N,
      |(∑ u ∈ s, w u x * bondKernel N β (rotateSpin u x) y) - bondKernel N β v y| ≤ ε := by
  let K := bondKernel N β
  let U (u : Rot N) := {x : Spin N | ‖K (rotateSpin u x) - K v‖ < ε}
  have ho (u : Rot N) : IsOpen (U u) :=
    isOpen_lt ((K.continuous.comp (rotateSpin u).continuous).sub continuous_const).norm
      continuous_const
  have hu : Set.univ ⊆ ⋃ u, U u := by
    intro x _
    let R := (ℝ ∙ (x.val - v.val))ᗮ.reflection
    have he : rotateSpin R x = v := Subtype.ext
      (Submodule.reflection_sub ((norm_eq_of_mem_sphere x).trans (norm_eq_of_mem_sphere v).symm))
    refine Set.mem_iUnion.mpr ⟨R, ?_⟩
    change ‖K (rotateSpin R x) - K v‖ < ε
    rwa [he, sub_self, norm_zero]
  obtain ⟨w, hw⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U ho hu
  let s := w.locallyFinite.finite_nonempty_of_compact.toFinset
  refine ⟨s, w, fun x y => ?_⟩
  have hsum : ∑ u ∈ s, w u x = 1 := by
    refine w.sum_finsupport' (Set.mem_univ x) fun u hu => ?_
    unfold s
    rw [Set.Finite.mem_toFinset]
    exact ⟨x, (w.mem_finsupport x).mp hu⟩
  have ht (u : Rot N) : |w u x * (K (rotateSpin u x) y - K v y)| ≤ w u x * ε := by
    by_cases hz : w u x = 0
    · simp [hz]
    have hlt : ‖K (rotateSpin u x) - K v‖ < ε := hw u (subset_closure hz)
    rw [abs_mul, abs_of_nonneg (w.nonneg u x), ← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (((K (rotateSpin u x) - K v).norm_coe_le_norm y).trans hlt.le) (w.nonneg u x)
  have he : (∑ u ∈ s, w u x * (K (rotateSpin u x) y - K v y)) =
      (∑ u ∈ s, w u x * K (rotateSpin u x) y) - K v y := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
  change |(∑ u ∈ s, w u x * K (rotateSpin u x) y) - K v y| ≤ ε
  rw [← he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun u _ => ht u).trans_eq ?_)
  rw [← Finset.sum_mul, hsum, one_mul]

end QFTModel.ONModel3D.StatisticalMechanics.CenterPlane
end
