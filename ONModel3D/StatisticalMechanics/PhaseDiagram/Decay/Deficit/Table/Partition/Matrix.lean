module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Base.Tensor
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Norms of a tensor product of tables with disjoint slots. The square norm is
multiplicative, and so is the operator norm for any division of the slots into rows
and columns. slow/stratum.md, "every slot factor is taken exactly twice". -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition

open Finset
open Tensor (square)

variable {α β : Type} [Fintype α] [Fintype β]

/-- The square norm of a finite family. -/
def size (u : α → ℝ) : ℝ := Real.sqrt (∑ p, u p ^ 2)

theorem size_nonneg (u : α → ℝ) : 0 ≤ size u := Real.sqrt_nonneg _

theorem size_sq (u : α → ℝ) : size u ^ 2 = ∑ p, u p ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

theorem square_eq {J V : Type} [DecidableEq J] [Fintype J] [Fintype V] (T : (J → V) → ℝ) :
    square T = size T := rfl

theorem size_equiv (e : α ≃ β) (u : β → ℝ) : size (fun p => u (e p)) = size u := by
  rw [size, size, Equiv.sum_comp e fun p => u p ^ 2]

theorem size_prod (u : α → ℝ) (v : β → ℝ) :
    size (fun p : α × β => u p.1 * v p.2) = size u * size v := by
  rw [size, size, size, ← Real.sqrt_mul (sum_nonneg fun _ _ => sq_nonneg _), sum_mul_sum,
    Fintype.sum_prod_type]
  simp only [mul_pow]

/-- The square sum of a function of two variables by rows. -/
theorem size_row (u : α × β → ℝ) : size (fun p => size fun q => u (p, q)) = size u := by
  rw [size, size, Fintype.sum_prod_type]
  simp only [size_sq]

theorem size_swap (u : α × β → ℝ) : size (fun p : β × α => u (p.2, p.1)) = size u :=
  size_equiv (Equiv.prodComm β α) u

/-- A matrix is bounded by `c` as a bilinear form. -/
def Bound (M : α → β → ℝ) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ (u : α → ℝ) (v : β → ℝ), |∑ p, ∑ q, M p q * u p * v q| ≤ c * size u * size v

theorem abs_sum_le (u v : α → ℝ) : |∑ p, u p * v p| ≤ size u * size v := by
  rw [size, size, ← Real.sqrt_mul (sum_nonneg fun _ _ => sq_nonneg _)]
  exact Real.abs_le_sqrt (sum_mul_sq_le_sq_mul_sq univ u v)

/-- The square norm bounds the operator norm. -/
theorem bound_size (M : α → β → ℝ) : Bound M (size fun p : α × β => M p.1 p.2) := by
  refine ⟨size_nonneg _, fun u v => ?_⟩
  have := abs_sum_le (fun p : α × β => M p.1 p.2) fun p => u p.1 * v p.2
  rw [size_prod, Fintype.sum_prod_type] at this
  simpa only [mul_assoc] using this

/-- The image of a vector under a bounded matrix. -/
theorem Bound.image {M : α → β → ℝ} {c : ℝ} (h : Bound M c) (u : α → ℝ) :
    size (fun q => ∑ p, M p q * u p) ≤ c * size u := by
  set w := fun q => ∑ p, M p q * u p with hw
  have k := h.2 u w
  have e : ∑ p, ∑ q, M p q * u p * w q = size w ^ 2 := by
    rw [size_sq, sum_comm]
    exact sum_congr rfl fun q _ => by rw [← sum_mul, sq]
  rw [e, abs_of_nonneg (sq_nonneg _), sq] at k
  rcases (size_nonneg w).eq_or_lt with h0 | h0
  · rw [← h0]; exact mul_nonneg h.1 (size_nonneg u)
  · exact le_of_mul_le_mul_right k h0

theorem bound_of_image {M : α → β → ℝ} {c : ℝ} (h0 : 0 ≤ c)
    (h : ∀ u : α → ℝ, size (fun q => ∑ p, M p q * u p) ≤ c * size u) : Bound M c := by
  refine ⟨h0, fun u v => ?_⟩
  have := abs_sum_le (fun q => ∑ p, M p q * u p) v
  simp only [sum_mul] at this
  rw [sum_comm] at this
  exact this.trans (mul_le_mul_of_nonneg_right (h u) (size_nonneg v))

theorem size_mono {u v : α → ℝ} (h : ∀ p, |u p| ≤ v p) : size u ≤ size v :=
  Real.sqrt_le_sqrt (sum_le_sum fun p _ => sq_le_sq.2 ((h p).trans (le_abs_self _)))

theorem size_const_mul {c : ℝ} (hc : 0 ≤ c) (u : α → ℝ) :
    size (fun p => c * u p) = c * size u := by
  simp only [size, mul_pow, ← mul_sum]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

/-- The tensor product of two bounded matrices. -/
theorem Bound.prod {α' β' : Type} [Fintype α'] [Fintype β'] {M : α → β → ℝ} {M' : α' → β' → ℝ}
    {c c' : ℝ} (h : Bound M c) (h' : Bound M' c') :
    Bound (fun (p : α × α') (q : β × β') => M p.1 q.1 * M' p.2 q.2) (c * c') := by
  refine bound_of_image (mul_nonneg h.1 h'.1) fun u => ?_
  set w : β × α' → ℝ := fun z => ∑ p, M p z.1 * u (p, z.2) with hw
  have h1 : size w ≤ c * size u := by
    rw [← size_swap, ← size_row, ← size_swap u, ← size_row fun p : α' × α => u (p.2, p.1),
      ← size_const_mul h.1]
    refine size_mono fun p => ?_
    rw [abs_of_nonneg (size_nonneg _)]
    exact h.image fun q => u (q, p)
  have h2 : size (fun q : β × β' => ∑ p : α × α', M p.1 q.1 * M' p.2 q.2 * u p) ≤ c' * size w := by
    rw [← size_row, ← size_row w, ← size_const_mul h'.1]
    refine size_mono fun q => ?_
    rw [abs_of_nonneg (size_nonneg _)]
    refine le_of_eq_of_le ?_ (h'.image fun p => w (q, p))
    congr 1
    ext q'
    rw [Fintype.sum_prod_type_right]
    refine sum_congr rfl fun p' _ => ?_
    rw [hw, mul_sum]
    exact sum_congr rfl fun p _ => by ring
  calc _ ≤ _ := h2
    _ ≤ c' * (c * size u) := mul_le_mul_of_nonneg_left h1 h'.1
    _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition
end
