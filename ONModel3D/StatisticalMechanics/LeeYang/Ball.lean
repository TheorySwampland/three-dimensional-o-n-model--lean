module

public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Module.Basic

/-! The affine image of the closed unit ball of coefficients,
continuity/cone-heat.md, lines 13–17 and 51–66. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

variable {E ι : Type*} [Fintype E] (b : ι → ℝ) (v : E → ι → ℝ)

def directions : Set (ι → ℝ) :=
  {x | ∃ w : E → ℝ, (∑ i, (w i)^2) ≤ 1 ∧ x = b + ∑ i, w i • v i}

theorem isCompact_directions : IsCompact (directions b v) := by
  let S := {w : E → ℝ | (∑ i, (w i)^2) ≤ 1}
  have hc : IsClosed S := isClosed_le
    (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2) continuous_const
  have hk : IsCompact S := by
    refine (isCompact_Icc (a := fun _ : E => (-1 : ℝ)) (b := fun _ => 1)).of_isClosed_subset hc ?_
    intro w hw
    have h (i : E) : |w i| ≤ 1 := by
      rw [← sq_le_one_iff_abs_le_one]
      exact (Finset.single_le_sum (f := fun j => (w j)^2) (fun j _ => sq_nonneg _)
        (Finset.mem_univ i)).trans hw
    exact ⟨fun i => (abs_le.mp (h i)).1, fun i => (abs_le.mp (h i)).2⟩
  have he : directions b v = (fun w : E → ℝ => b + ∑ i, w i • v i) '' S := by
    ext x
    simp only [directions, Set.mem_ofPred_eq, Set.mem_image, S, eq_comm (a := x)]
  rw [he]
  exact hk.image (continuous_const.add
    (continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const))

theorem convex_directions : Convex ℝ (directions b v) := by
  rintro _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩ a c ha hc hac
  refine ⟨fun i => a * u i + c * w i, ?_, ?_⟩
  · have hsq : ConvexOn ℝ Set.univ (fun x : ℝ => x^2) := even_two.convexOn_pow
    calc
      _ ≤ ∑ i, (a * (u i)^2 + c * (w i)^2) :=
        Finset.sum_le_sum fun i _ =>
          hsq.2 (Set.mem_univ (u i)) (Set.mem_univ (w i)) ha hc hac
      _ = a * (∑ i, (u i)^2) + c * (∑ i, (w i)^2) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ a * 1 + c * 1 := add_le_add (mul_le_mul_of_nonneg_left hu ha)
        (mul_le_mul_of_nonneg_left hw hc)
      _ = 1 := by simp [hac]
  · simp only [smul_add, Finset.smul_sum, add_smul, mul_smul, Finset.sum_add_distrib]
    rw [add_add_add_comm, ← add_smul, hac, one_smul]

theorem self_mem_directions : b ∈ directions b v :=
  ⟨0, by simp, by simp⟩

theorem line_mem_directions {w : E → ℝ} (hw : (∑ i, (w i)^2) ≤ 1)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    b + t • (∑ i, w i • v i) ∈ directions b v := by
  refine ⟨fun i => t * w i, ?_, ?_⟩
  · simp only [mul_pow, ← Finset.mul_sum]
    have ht' : t^2 ≤ 1 := (sq_le_one_iff_abs_le_one t).mpr (abs_le.mpr ht)
    exact (mul_le_mul_of_nonneg_left hw (sq_nonneg t)).trans (by simpa using ht')
  · simp only [Finset.smul_sum, mul_smul]

theorem axis_mem_directions (i : E) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    b + t • v i ∈ directions b v := by
  classical
  have hw : (∑ j : E, (if j = i then (1 : ℝ) else 0)^2) ≤ 1 := by simp
  simpa [ite_smul] using line_mem_directions b v (w := fun j => if j = i then 1 else 0) hw ht

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
end
