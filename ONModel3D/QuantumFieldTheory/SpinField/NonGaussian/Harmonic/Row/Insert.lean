module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Row.Walk

/-! Split at the first visit to a newly admitted index. The contribution with exactly one visit yields the increment used in the background comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Row

open Filter
open scoped Topology
variable {ι : Type} [Fintype ι] {V : ι → ι → ℝ} {S T : Finset ι} {i j k : ι}

namespace Small
variable (h : Small V)
include h

theorem paths_eq (S : Finset ι) (i j : ι) :
    paths V S i j = V i j + 2 * ∑ k ∈ S, V i k * paths V S k j := by
  refine tendsto_nhds_unique ((h.tends S i j).comp (tendsto_add_atTop_nat 1)) ?_
  simp only [Function.comp_def,walk]
  exact tendsto_const_nhds.add (tendsto_const_nhds.mul
    (tendsto_finsetSum _ fun k _ => tendsto_const_nhds.mul (h.tends S k j)))

theorem le_paths (S : Finset ι) (i j : ι) : V i j ≤ paths V S i j := by
  rw [h.paths_eq]
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ =>
    mul_nonneg (h.nonneg ..) (h.paths_nonneg ..)))

theorem paths_mono (hst : S ⊆ T) (i j : ι) : paths V S i j ≤ paths V T i j := by
  refine le_of_tendsto (h.tends S i j) (Eventually.of_forall fun n => ?_)
  induction n generalizing i with
  | zero => exact h.paths_nonneg T i j
  | succ n ih =>
    rw [walk,h.paths_eq T i j]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    exact (Finset.sum_le_sum (s := S) fun b _ =>
      mul_le_mul_of_nonneg_left (ih b) (h.nonneg i b)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hst
          fun _ _ _ => mul_nonneg (h.nonneg ..) (h.paths_nonneg ..))

variable [DecidableEq ι]

theorem one_more (hk : k ∉ S) (i j : ι) :
    paths V S i j + 2 * paths V S i k * paths V (insert k S) k j ≤
      paths V (insert k S) i j := by
  let T := insert k S
  let X := paths V T k j
  refine le_of_tendsto ((h.tends S i j).add
    ((tendsto_const_nhds.mul (h.tends S i k)).mul tendsto_const_nhds))
      (Eventually.of_forall fun n => ?_)
  induction n generalizing i with
  | zero => simpa only [walk,mul_zero,zero_mul,add_zero] using h.paths_nonneg T i j
  | succ n ih =>
    have hu : (∑ b ∈ S, V i b * (walk V S n b j + 2 * walk V S n b k * X)) ≤
        ∑ b ∈ S, V i b * paths V T b j :=
      Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (ih b) (h.nonneg ..)
    change walk V S (n+1) i j + 2 * walk V S (n+1) i k * X ≤ paths V (insert k S) i j
    conv_rhs => rw [h.paths_eq,Finset.sum_insert hk]
    simp only [walk]
    change _ ≤ V i j + 2 * (V i k * X + ∑ b ∈ S, V i b * paths V T b j)
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl hu) (by norm_num)))
    simp only [mul_add,Finset.sum_add_distrib]
    simp_rw [show ∀ b, V i b * (2 * walk V S n b k * X) =
      2 * (V i b * walk V S n b k) * X from fun _ => by ring,← Finset.sum_mul,← Finset.mul_sum]
    exact le_of_eq (by ring)

theorem via (hk : k ∉ S) (i j : ι) :
    paths V S i j + 2 * paths V S i k * paths V S k j ≤ paths V (insert k S) i j :=
  le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (h.paths_mono (Finset.subset_insert k S) k j)
      (mul_nonneg (by norm_num) (h.paths_nonneg ..)))) (h.one_more hk i j)

end Small

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Row
end
