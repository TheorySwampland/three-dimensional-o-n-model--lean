module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Pivot.Graph
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Site.Sphere
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare.Stable

/-! The quadratic weight damps precisely the coordinates outside
the preferred plane. On the unit sphere this is an easy-plane factor times
a constant independent of the spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Pivot

open Finset MeasureTheory Moderate
open Moderate.Coupling (Distinct)
open scoped InnerProductSpace

open Stiffness.Predict (flatten)

variable {N : ℕ+} {a b c d : Fin N}

def outside (a b : Fin N) (z : SpinSpace N) : ℝ :=
  ∑ k, if k = a ∨ k = b then 0 else z k ^ 2

theorem outside_eq (hab : a ≠ b) (z : Spin N) : outside a b z.val = 1 - planar a b z := by
  have he (k : Fin N) : (if k = a ∨ k = b then 0 else z.val k ^ 2) =
      z.val k ^ 2 - (if k = a then z.val k ^ 2 else 0) - (if k = b then z.val k ^ 2 else 0) := by
    by_cases ha : k = a
    · subst k
      simp [hab]
    · simp [ha]
      split_ifs <;> simp
  simp only [outside, he, sum_sub_distrib, Moderate.Site.sum_sq, sum_ite_eq', mem_univ, ite_true,
    planar]
  ring

theorem outside_nonneg (a b : Fin N) (z : SpinSpace N) : 0 ≤ outside a b z :=
  sum_nonneg fun _ _ => by split_ifs <;> first | exact le_rfl | exact sq_nonneg _

theorem outside_le (hab : a ≠ b) (z : Spin N) : outside a b z.val ≤ 1 := by
  rw [outside_eq hab]
  exact sub_le_self _ (Compare.planar_nonneg a b _)

theorem outside_congr {x y : SpinSpace N} (h : ∀ k, k ≠ a → k ≠ b → x k = y k) :
    outside a b x = outside a b y := by
  refine sum_congr rfl fun k _ => ?_
  split_ifs with hk
  · rfl
  · rw [h k (not_or.mp hk).1 (not_or.mp hk).2]

theorem outside_step (had : a ≠ d) (hbd : b ≠ d) (z : SpinSpace N) (t : ℝ) :
    outside a b (z + t • EuclideanSpace.single d 1) = outside a b z + (2 * t * z d + t^2) := by
  rw [add_comm (outside a b z), ← sub_eq_iff_eq_add, outside, outside, ← sum_sub_distrib,
    sum_eq_single d]
  · simp [had.symm, hbd.symm]
    ring
  · intro k _ hk
    simp [hk]
  · simp

variable {T : Type} [Fintype T]

def penalty (a b : Fin N) (s : ℝ) (y : Vertex T → SpinSpace N) : ℝ :=
  ∑ i, load s i * outside a b (y i)

theorem cost_eq (a b : Fin N) (s : ℝ) (y : Vertex T → SpinSpace N) :
    Gaussian.cost (B a b s) (flatten y) = 2 * penalty a b s y := by
  rw [Gaussian.cost, penalty, Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hl : load (2*s) i = 2 * load s i := by cases i <;> simp [load]
  rw [outside, Finset.mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_eq_single k]
  · simp only [B, Matrix.diagonal_apply_eq, flatten, hl]
    split_ifs <;> ring
  · intro l _ hl'
    simp [B, Matrix.diagonal_apply_ne _ (Ne.symm hl')]
  · simp

theorem weight_eq (a b : Fin N) (s : ℝ) (y : Vertex T → SpinSpace N) :
    Wick.weight (B a b s) y = Real.exp (-penalty a b s y) := by
  rw [Wick.weight, Gaussian.damp, cost_eq]
  congr 1
  ring

theorem penalty_eq (hab : a ≠ b) (s : ℝ) (σ : Vertex T → Spin N) :
    penalty a b s (fun i => (σ i).val) =
      s * Fintype.card T - s * ∑ i, planar a b (σ (.inr i)) := by
  simp only [penalty, Fintype.sum_sum_type, load, Sum.elim_inl, Sum.elim_inr, zero_mul,
    sum_const_zero, zero_add, outside_eq hab, ← Finset.mul_sum, sum_sub_distrib, sum_const,
    card_univ, nsmul_eq_mul, mul_one, mul_sub]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Pivot
end
