module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Summation.Past
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecificLimits.Normed

/-! # An inverse preserving unconditional summability -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Summation

open Finset Filter
open scoped Topology

variable {ι E : Type*} [DecidableEq ι] [Fintype ι] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E] {i : ι} {q : ℝ} {f : (ι → ℕ) → E}

omit [DecidableEq ι] [Fintype ι] [NormedSpace ℝ E] in
private theorem partial_bound (hf : Summable f) :
    ∃ B : ℝ, ∀ s : Finset (ι → ℕ), ‖∑ n ∈ s, f n‖ ≤ B := by
  classical
  obtain ⟨u,hu⟩ := summable_iff_vanishing_norm.mp hf 1 one_pos
  refine ⟨(∑ n ∈ u, ‖f n‖) + 1,fun s => ?_⟩
  rw [← sum_inter_add_sum_sdiff s u f]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_sum_le _ _).trans (sum_le_sum_of_subset_of_nonneg inter_subset_right
      (fun _ _ _ => norm_nonneg _))) (hu _ sdiff_disjoint).le)

/-- The geometric convolution of an unconditionally summable family
is unconditionally summable. No sum of norms is assumed here. -/
theorem hasSum_restore (i : ι) (hq : 0 ≤ q) (hq' : q < 1) (hf : Summable f) :
    HasSum (restore i q f) (∑' k : ℕ, q^k • ∑' n, f n) := by
  obtain ⟨B,hB⟩ := partial_bound hf
  have hs := (summable_geometric_of_lt_one hq hq').mul_right B
  let g (s : Finset (ι → ℕ)) (k : ℕ) := q^k • ∑ n ∈ past i k s, f n
  have ht (k : ℕ) :
      Tendsto (g · k) atTop (𝓝 (q^k • ∑' n, f n)) :=
    (hf.hasSum.comp (tendsto_past i k)).const_smul _
  have hb (s : Finset (ι → ℕ)) (k : ℕ) : ‖g s k‖ ≤ q^k * B := by
    dsimp only [g]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hq _)]
    exact mul_le_mul_of_nonneg_left (hB _) (pow_nonneg hq _)
  have hu := tendsto_tsum_of_dominated_convergence (f := g) hs ht (Eventually.of_forall hb)
  exact hu.congr (fun s => (sum_restore i q f s).symm)

theorem summable_of_D (hq : 0 ≤ q) (hq' : q < 1) (hf : Summable (D i q f)) :
    Summable f := by
  simpa only [restore_D] using (hasSum_restore i hq hq' hf).summable
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Summation
end
