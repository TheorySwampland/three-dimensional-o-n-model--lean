module

public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Neighbor
import Mathlib.Tactic

/-! Summing the sign costs over one layer of neighbors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional

open Finset MeasureTheory
variable {I : Type} [Fintype I] {K : ℝ} {a : I → I → ℝ}

structure Rows (a : I → I → ℝ) (K : ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ a i j
  symm : ∀ i j, a i j = a j i
  row : ∀ i, ∑ j, a i j ≤ K

theorem Rows.K_nonneg [Nonempty I] (ha : Rows a K) : 0 ≤ K := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact (sum_nonneg fun j _ => ha.nonneg i j).trans (ha.row i)

theorem Rows.col (ha : Rows a K) (j : I) : ∑ i, a i j ≤ K := by
  simp_rw [fun i => ha.symm i j]
  exact ha.row j

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
  {N : ℕ+} {H : (T → Spin N) → ℝ} {μ : Measure (T → Spin N)} {a : T → T → ℝ}

def wide (p : Site →+ T) (a : T → T → ℝ) (i j : T) := rect a (near p i) (near p j)

theorem sum_near (p : Site →+ T) {f : T → ℝ} (hf : ∀ i, 0 ≤ f i) :
    ∑ i, ∑ j ∈ near p i, f j ≤ 7 * ∑ j, f j := by
  have hm (i : T) (g : T → ℝ) :
      ∑ j ∈ near p i, g j = ∑ j, if j ∈ near p i then g j else 0 := by
    rw [← sum_filter]
    exact congrArg (fun s => ∑ j ∈ s, g j) (by ext; simp)
  rw [sum_congr rfl (fun i _ => hm i f), sum_comm, mul_sum]
  refine sum_le_sum fun j _ => ?_
  simp_rw [fun i => near_symm p i j]
  rw [← hm j (fun _ => f j), sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_near p j) (hf j)

theorem Budget.wide (ha : Budget μ H K a) (p : Site →+ T) : Rows (wide p a) (49 * K) := by
  refine ⟨fun _ _ => ha.rect_nonneg _ _, fun _ _ => ha.rect_comm _ _, fun i => ?_⟩
  unfold Conditional.wide rect
  rw [sum_comm]
  refine (sum_le_sum fun x _ => (sum_near p (ha.nonneg x)).trans
    (mul_le_mul_of_nonneg_left (ha.row x) (by norm_num : (0:ℝ) ≤ 7))).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have hn : ((near p i).card : ℝ) ≤ 7 := by exact_mod_cast card_near p i
  exact (mul_le_mul_of_nonneg_right hn (mul_nonneg (by norm_num) ha.K_nonneg)).trans_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional
end
