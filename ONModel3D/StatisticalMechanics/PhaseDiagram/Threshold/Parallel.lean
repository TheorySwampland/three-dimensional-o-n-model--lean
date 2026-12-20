module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Orthogonal
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Tactic.Ring

/-! Spherical moments with one inserted linear coordinate.
See continuity/star.md, lines 15–22. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold

open MeasureTheory
open scoped InnerProductSpace

variable {N : ℕ+}

private theorem orthogonal_moment (H w : SpinSpace N) (n : ℕ) (hw : ⟪H,w⟫_ℝ = 0) :
    (∫ s : Spin N, ⟪s.val,w⟫_ℝ * ⟪s.val,H⟫_ℝ ^ n ∂sphereLaw N) = 0 := by
  let U := (ℝ ∙ H).reflection
  have hH : U.symm H = H :=
    Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self H)
  have hneg : U.symm w = -w :=
    Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg
      (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hw)
  have he (s : Spin N) : (rotateSpin U s).val = U s.val := rfl
  have h := (rotateSpin_measurePreserving U).integral_comp (rotateSpin U).measurableEmbedding
    (fun s => ⟪s.val,w⟫_ℝ * ⟪s.val,H⟫_ℝ ^ n)
  simp only [he, U.inner_map_eq_flip, hH, hneg, inner_neg_right, neg_mul, integral_neg] at h
  exact neg_eq_self.mp h

theorem parallel_moment (H v : SpinSpace N) (n : ℕ) :
    ‖H‖^2 * (∫ s : Spin N, ⟪s.val,v⟫_ℝ * ⟪s.val,H⟫_ℝ^n ∂sphereLaw N) =
      ⟪H,v⟫_ℝ * (∫ s : Spin N, ⟪s.val,H⟫_ℝ^(n+1) ∂sphereLaw N) := by
  let w := ‖H‖^2 • v - ⟪H,v⟫_ℝ • H
  have hw : ⟪H,w⟫_ℝ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, mul_comm, sub_self]
  have hc (a : SpinSpace N) : Continuous (fun s : Spin N => ⟪s.val,a⟫_ℝ) :=
    continuous_subtypeVal.inner (𝕜 := ℝ) continuous_const
  have hi : Integrable (fun s : Spin N => ⟪s.val,v⟫_ℝ * ⟪s.val,H⟫_ℝ ^ n) (sphereLaw N) :=
    ((hc v).mul ((hc H).pow n)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj : Integrable (fun s : Spin N => ⟪s.val,H⟫_ℝ ^ (n+1)) (sphereLaw N) :=
    ((hc H).pow _).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← sub_eq_zero, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub (hi.const_mul _) (hj.const_mul _), ← orthogonal_moment H w n hw]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  simp only [w, inner_sub_right, real_inner_smul_right, pow_succ]
  ring

theorem mixed_zero (H v : SpinSpace N) (n : ℕ) :
    (∫ s : Spin N, ⟪s.val,v⟫_ℝ * ⟪s.val,H⟫_ℝ^(2*n) ∂sphereLaw N) = 0 := by
  let U := LinearIsometryEquiv.neg ℝ (E := SpinSpace N)
  have he (s : Spin N) : (rotateSpin U s).val = -s.val := rfl
  have h := (rotateSpin_measurePreserving U).integral_comp (rotateSpin U).measurableEmbedding
    (fun s => ⟪s.val,v⟫_ℝ * ⟪s.val,H⟫_ℝ ^ (2*n))
  simp only [he, inner_neg_left, (even_two_mul n).neg_pow, neg_mul, integral_neg] at h
  exact neg_eq_self.mp h

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold
