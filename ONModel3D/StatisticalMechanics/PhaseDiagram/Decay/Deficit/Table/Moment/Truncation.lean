module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Factorial
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Partial sums of the exponential series: the lower bound for an even degree
and the comparison of a product of four partial sums with the partial sum of the
total, non-gaussianity/positive/polynomial.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment

open Finset

/-- The partial sum of the exponential series up to the degree `M`. -/
def partialExp (M : ℕ) (x : ℝ) : ℝ := ∑ b ∈ range (M + 1), x ^ b / (b.factorial : ℝ)

theorem partialExp_zero (M : ℕ) : partialExp M 0 = 1 := by
  rw [partialExp, sum_eq_single 0] <;> simp +contextual

theorem partialExp_le_exp {M : ℕ} {x : ℝ} (hx : 0 ≤ x) : partialExp M x ≤ Real.exp x :=
  Real.sum_le_exp_of_nonneg hx _

theorem hasDerivAt_partialExp (M : ℕ) (x : ℝ) :
    HasDerivAt (partialExp (M + 1)) (partialExp M x) x := by
  have h : ∀ b ∈ range (M + 2), HasDerivAt (fun y : ℝ => y ^ b / (b.factorial : ℝ))
      (b * x ^ (b - 1) / (b.factorial : ℝ)) x := fun b _ => (hasDerivAt_pow b x).div_const _
  have := HasDerivAt.fun_sum h
  refine this.congr_deriv ?_
  rw [sum_range_succ', partialExp]
  simp only [Nat.cast_zero, zero_mul, zero_div, add_zero, Nat.add_sub_cancel]
  refine sum_congr rfl fun b _ => ?_
  rw [Nat.factorial_succ]; push_cast
  field_simp

theorem partialExp_sub_exp_sign (M : ℕ) : ∀ x ≤ 0, 0 ≤ (-1) ^ M * (partialExp M x - Real.exp x) := by
  induction M with
  | zero =>
    intro x hx
    simpa [partialExp] using hx
  | succ M ih =>
    have d (x : ℝ) : HasDerivAt (fun x => (-1) ^ (M + 1) * (partialExp (M + 1) x - Real.exp x))
        ((-1) ^ (M + 1) * (partialExp M x - Real.exp x)) x :=
      ((hasDerivAt_partialExp M x).sub (Real.hasDerivAt_exp x)).const_mul _
    have anti : AntitoneOn (fun x => (-1) ^ (M + 1) * (partialExp (M + 1) x - Real.exp x))
        (Set.Iic 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Iic 0)
        (fun x _ => (d x).continuousAt.continuousWithinAt)
        (fun x _ => (d x).differentiableAt.differentiableWithinAt) fun x hx => ?_
      rw [(d x).deriv, pow_succ]
      have := ih x (interior_subset hx)
      linarith
    intro x hx
    have := anti (Set.mem_Iic.2 hx) (Set.mem_Iic.2 le_rfl) hx
    simpa [partialExp_zero] using this

/-- For an even degree the partial sum is positive everywhere. -/
theorem exp_le_partialExp {M : ℕ} (hM : Even M) {x y : ℝ} (hy : y ≤ 0) (h : y ≤ x) :
    Real.exp y ≤ partialExp M x := by
  rcases le_total x 0 with c | c
  · have := partialExp_sub_exp_sign M x c
    rw [hM.neg_one_pow, one_mul, sub_nonneg] at this
    exact (Real.exp_le_exp.2 h).trans this
  · refine (Real.exp_le_one_iff.2 hy).trans ?_
    rw [partialExp, sum_range_succ']
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, le_add_iff_nonneg_left]
    exact sum_nonneg fun b _ => by positivity

theorem sum_pow_div_factorial {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) (b : ℕ) :
    (∑ i, x i) ^ b / (b.factorial : ℝ) =
      ∑ a ∈ piAntidiag univ b, ∏ i, x i ^ a i / ((a i).factorial : ℝ) := by
  rw [sum_pow_eq_sum_piAntidiag, sum_div]
  refine sum_congr rfl fun a ha => ?_
  have hb : ∑ i, a i = b := (mem_piAntidiag.1 ha).1
  have h := Nat.multinomial_spec univ a
  rw [hb] at h
  have h' : (∏ i, ((a i).factorial : ℝ)) * (Nat.multinomial univ a : ℝ) = b.factorial := by
    exact_mod_cast h
  have p : (∏ i, ((a i).factorial : ℝ)) ≠ 0 :=
    prod_ne_zero_iff.2 fun i _ => by exact_mod_cast (a i).factorial_ne_zero
  have q : (b.factorial : ℝ) ≠ 0 := by exact_mod_cast b.factorial_ne_zero
  rw [prod_div_distrib, div_eq_div_iff q p, ← h']
  ring

/-- The product of partial sums differs from the partial sum of the total only in
the degrees above `M`. -/
theorem abs_prod_partialExp_sub_le {ι : Type} [Fintype ι] [DecidableEq ι] (M : ℕ) (x : ι → ℝ) :
    |∏ i, partialExp M (x i) - partialExp M (∑ i, x i)| ≤
      ∑ b ∈ Ico (M + 1) (Fintype.card ι * M + 1), (∑ i, |x i|) ^ b / (b.factorial : ℝ) := by
  rcases isEmpty_or_nonempty ι with hE | hN
  · simp [partialExp_zero]
  let g : (ι → ℕ) → ℝ := fun a => ∏ i, x i ^ a i / ((a i).factorial : ℝ)
  let Q : Finset (ι → ℕ) := Fintype.piFinset fun _ => range (M + 1)
  let T : ℕ → ℝ := fun b => ∑ a ∈ Q with ∑ i, a i = b, g a
  have hQ (a) : a ∈ Q ↔ ∀ i, a i ≤ M := by simp [Q, Fintype.mem_piFinset]
  have expand : ∏ i, partialExp M (x i) = ∑ b ∈ range (Fintype.card ι * M + 1), T b := by
    simp only [partialExp, prod_univ_sum]
    refine (sum_fiberwise_of_maps_to (fun a ha => ?_) _).symm
    rw [mem_range, Nat.lt_succ_iff]
    refine (sum_le_sum fun i _ => (hQ a).1 ha i).trans ?_
    simp
  have card : 1 ≤ Fintype.card ι := Fintype.card_pos
  have le : M + 1 ≤ Fintype.card ι * M + 1 := by nlinarith
  have low : ∑ b ∈ range (M + 1), T b = partialExp M (∑ i, x i) := by
    refine sum_congr rfl fun b hb => ?_
    rw [sum_pow_div_factorial]
    refine sum_congr ?_ fun _ _ => rfl
    ext a
    simp only [mem_filter, mem_piAntidiag, mem_univ, implies_true, and_true, hQ]
    refine ⟨fun h => h.2, fun h => ⟨fun i => ?_, h⟩⟩
    have := single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ i)
    rw [h] at this
    have := mem_range.1 hb
    omega
  rw [expand, range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le _) le, ← range_eq_Ico, low,
    add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)
  rw [sum_pow_div_factorial]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg (t := piAntidiag univ b) (fun a ha => ?_)
    fun _ _ _ => abs_nonneg _).trans (le_of_eq (sum_congr rfl fun a _ => ?_))
  · simpa [mem_piAntidiag] using (mem_filter.1 ha).2
  · simp only [g, abs_prod, abs_div, abs_pow, Nat.abs_cast]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment
end
