module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Symmetric.Definition
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.BigOperators.Field

/-! The square norm of a symmetrized table is at most the average contraction of
the table with its images under any finite group of permutations of the slots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Symmetric

open Finset

open Tensor

variable {ι V H : Type} [Fintype ι] [DecidableEq ι] [Fintype V]

theorem square_sq (T : (ι → V) → ℝ) : square T ^ 2 = ∑ x, T x ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

theorem square_nonneg (T : (ι → V) → ℝ) : 0 ≤ square T := Real.sqrt_nonneg _

theorem sum_permute (π : Equiv.Perm ι) (f : (ι → V) → ℝ) :
    ∑ x : ι → V, f (fun i => x (π i)) = ∑ x, f x :=
  (Equiv.arrowCongr π.symm (Equiv.refl V)).sum_comp f

theorem symmetrize_square_le (T : (ι → V) → ℝ) :
    ∑ x, symmetrize T x ^ 2 ≤ ∑ x, T x ^ 2 := by
  have pos : (0:ℝ) < ((Fintype.card ι).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have point (x : ι → V) : symmetrize T x ^ 2 ≤
      (∑ π : Equiv.Perm ι, T (fun i => x (π i)) ^ 2) / ((Fintype.card ι).factorial : ℝ) := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Equiv.Perm ι)))
      (f := fun π => T fun i => x (π i))
    rw [card_univ, Fintype.card_perm] at this
    rw [symmetrize, div_pow, div_le_div_iff₀ (by positivity) pos]
    nlinarith
  refine (sum_le_sum fun x _ => point x).trans (le_of_eq ?_)
  rw [← sum_div, sum_comm]
  simp_rw [sum_permute _ fun x => T x ^ 2]
  rw [sum_const, card_univ, Fintype.card_perm, nsmul_eq_mul]
  field_simp

variable [Group H] [Fintype H]

/-- The average over the image of a finite group. -/
def average (g : H →* Equiv.Perm ι) (T : (ι → V) → ℝ) (x : ι → V) : ℝ :=
  (∑ h, T fun i => x (g h i)) / (Fintype.card H : ℝ)

omit [Fintype V] in
theorem symmetrize_average (g : H →* Equiv.Perm ι) (T : (ι → V) → ℝ) :
    symmetrize (average g T) = symmetrize T := by
  have pos : (0:ℝ) < (Fintype.card H : ℝ) := by exact_mod_cast Fintype.card_pos
  ext x
  unfold symmetrize average
  congr 1
  rw [← sum_div, sum_comm]
  have (h : H) : ∑ π : Equiv.Perm ι, T (fun i => x (π (g h i))) =
      ∑ π : Equiv.Perm ι, T fun i => x (π i) :=
    Equiv.sum_comp (Equiv.mulRight (g h)) fun π : Equiv.Perm ι => T fun i => x (π i)
  simp_rw [this]
  rw [sum_const, card_univ, nsmul_eq_mul]
  field_simp

theorem average_square (g : H →* Equiv.Perm ι) (T : (ι → V) → ℝ) :
    ∑ x, average g T x ^ 2 =
      (∑ h, ∑ x, T x * T fun i => x (g h i)) / (Fintype.card H : ℝ) := by
  have pos : (0:ℝ) < (Fintype.card H : ℝ) := by exact_mod_cast Fintype.card_pos
  have move (h h' : H) : ∑ x : ι → V, T (fun i => x (g h i)) * T (fun i => x (g h' i)) =
      ∑ x, T x * T fun i => x (g (h⁻¹ * h') i) := by
    rw [← sum_permute (g h) fun x => T x * T fun i => x (g (h⁻¹ * h') i)]
    refine sum_congr rfl fun x _ => ?_
    congr 3
    ext i
    change x (g h' i) = x ((g h * g (h⁻¹ * h')) i)
    rw [← map_mul, mul_inv_cancel_left]
  have : ∑ x, average g T x ^ 2 = (∑ h, ∑ h', ∑ x : ι → V,
      T (fun i => x (g h i)) * T (fun i => x (g h' i))) / (Fintype.card H : ℝ) ^ 2 := by
    simp_rw [average, div_pow, sq, sum_mul_sum]
    rw [← sum_div, sum_comm]
    congr 1
    exact sum_congr rfl fun h _ => sum_comm
  rw [this]
  simp_rw [move]
  have shift (h : H) : ∑ h', ∑ x : ι → V, T x * T (fun i => x (g (h⁻¹ * h') i)) =
      ∑ h', ∑ x : ι → V, T x * T fun i => x (g h' i) :=
    Equiv.sum_comp (Equiv.mulLeft h⁻¹) fun h' => ∑ x : ι → V, T x * T fun i => x (g h' i)
  simp_rw [shift]
  rw [sum_const, card_univ, nsmul_eq_mul]
  field_simp

/-- The square norm after symmetrization is at most the average contraction. -/
theorem symmetrize_square_le_average (g : H →* Equiv.Perm ι) (T : (ι → V) → ℝ) :
    square (symmetrize T) ^ 2 ≤
      (∑ h, |∑ x, T x * T fun i => x (g h i)|) / (Fintype.card H : ℝ) := by
  rw [square_sq, ← symmetrize_average g T]
  refine (symmetrize_square_le _).trans ?_
  rw [average_square]
  gcongr
  exact le_abs_self _

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Symmetric
end
