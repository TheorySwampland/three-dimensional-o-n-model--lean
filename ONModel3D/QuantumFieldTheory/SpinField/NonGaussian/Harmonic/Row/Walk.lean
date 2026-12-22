module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget.Dyadic.Log
public import Mathlib.Topology.Order.MonotoneConvergence

/-! Sum walks with their internal vertices restricted to an arbitrary finite set. Repeated visits are allowed. The row budget is independent of the number of centers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Row

open Filter
open scoped Topology
variable {ι : Type} [Fintype ι] {V : ι → ι → ℝ} {S T : Finset ι} {i j k : ι}

structure Small (V : ι → ι → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ V i j
  row : ∀ i, (∑ j, V i j) ≤ 1/16

def walk (V : ι → ι → ℝ) (S : Finset ι) : ℕ → ι → ι → ℝ
  | 0, _, _ => 0
  | n+1, i, j => V i j + 2 * ∑ k ∈ S, V i k * walk V S n k j

def paths (V : ι → ι → ℝ) (S : Finset ι) (i j : ι) := ⨆ n, walk V S n i j

namespace Small
variable (h : Small V)
include h

theorem positive (S : Finset ι) (n : ℕ) (i j : ι) : 0 ≤ walk V S n i j := by
  induction n generalizing i with
  | zero => exact le_rfl
  | succ n ih =>
    rw [walk]
    exact add_nonneg (h.nonneg _ _) (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun k _ => mul_nonneg (h.nonneg _ _) (ih _)))

theorem step (S : Finset ι) (n : ℕ) (i j : ι) : walk V S n i j ≤ walk V S (n+1) i j := by
  induction n generalizing i with
  | zero => exact h.positive S 1 i j
  | succ n ih =>
    conv_lhs => rw [walk]
    conv_rhs => rw [walk]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (ih k) (h.nonneg _ _))
      (by norm_num))

theorem walk_sum (S : Finset ι) (n : ℕ) (i : ι) : (∑ j, walk V S n i j) ≤ 1/8 := by
  induction n generalizing i with
  | zero => norm_num [walk]
  | succ n ih =>
    simp only [walk,Finset.sum_add_distrib,← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hu : (∑ k ∈ S, V i k) ≤ 1/16 :=
      (Finset.sum_le_univ_sum_of_nonneg fun _ => h.nonneg _ _).trans (h.row i)
    have hh : (∑ k ∈ S, ∑ j, V i k * walk V S n k j) ≤ (∑ k ∈ S, V i k) * (1/8) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun k _ => by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (ih k) (h.nonneg _ _)
    linarith only [hu,hh,h.row i]

theorem le_one (S : Finset ι) (n : ℕ) (i j : ι) : walk V S n i j ≤ 1/8 :=
  (Finset.single_le_sum (fun k _ => h.positive S n i k) (Finset.mem_univ j)).trans
    (h.walk_sum S n i)

theorem tends (S : Finset ι) (i j : ι) :
    Tendsto (fun n => walk V S n i j) atTop (𝓝 (paths V S i j)) :=
  tendsto_atTop_ciSup (monotone_nat_of_le_succ (fun n => h.step S n i j))
    ⟨1/8,by rintro _ ⟨n,rfl⟩; exact h.le_one S n i j⟩

theorem paths_nonneg (S : Finset ι) (i j : ι) : 0 ≤ paths V S i j :=
  ge_of_tendsto (h.tends S i j) (Eventually.of_forall fun n => h.positive S n i j)

theorem paths_sum (S : Finset ι) (i : ι) : (∑ j, paths V S i j) ≤ 1/8 :=
  le_of_tendsto (tendsto_finsetSum _ fun j _ => h.tends S i j)
    (Eventually.of_forall fun n => h.walk_sum S n i)

end Small

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Row
end
