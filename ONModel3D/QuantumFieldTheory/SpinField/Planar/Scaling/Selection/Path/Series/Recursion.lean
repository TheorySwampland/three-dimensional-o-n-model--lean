module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series.Product

/-! A triangular coefficient recursion for one-sided inverses. Only the
constant coefficient is inverted. Every degree is a finite sum and a
continuous linear image of previously constructed coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series

open Filter Asymptotics Finset Meet

variable {ι E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {l : Filter ι}

/-- Solve the formal bilinear equation with constant right hand side. -/
def solve (L : F →L[ℝ] G →L[ℝ] H) (A : FormalMultilinearSeries ℝ E F)
    (B : H →L[ℝ] G) (c : H) : (n : ℕ) → E [×n]→L[ℝ] G
  | 0 => ContinuousMultilinearMap.uncurry0 ℝ E (B c)
  | n+1 => -(B.compContinuousMultilinearMap (∑ i ∈ range (n+1),
      if hi : i ≤ n then block L (show i+1+(n-i) = n+1 by omega)
        (A (i+1)) (solve L A B c (n-i)) else 0))
termination_by n => n
decreasing_by omega

def inverse (L : F →L[ℝ] G →L[ℝ] H) (A : Family ι E F) (B : ι → H →L[ℝ] G) (c : H) :
    Family ι E G := fun t => solve L (A t) (B t) c

theorem inverse_diag (L : F →L[ℝ] G →L[ℝ] H) (A : Family ι E F)
    (B : ι → H →L[ℝ] G) (c : H) (t : ι) (he : ∀ y, L (origin (A t)) (B t y) = y)
    (n : ℕ) (x : E) : product L A (inverse L A B c) t n (fun _ => x) =
      constFormalMultilinearSeries ℝ E c n (fun _ => x) := by
  have h₀ : A t 0 (fun _ => x) = origin (A t) := congrArg (A t 0) (Subsingleton.elim _ _)
  rw [diag]
  cases n with
  | zero =>
    rw [Nat.zero_add, sum_range_one, Nat.sub_zero, h₀, inverse, solve]
    exact he c
  | succ n =>
    rw [sum_range_succ', h₀, Nat.sub_zero, constFormalMultilinearSeries_apply_succ, zero_apply]
    simp only [inverse]
    rw [solve, neg_apply, map_neg,
      ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply, he, sum_apply]
    apply add_neg_eq_zero.mpr
    refine sum_congr rfl fun i hi => ?_
    rw [Nat.succ_sub_succ_eq_sub, dite_eq_left (Nat.le_of_lt_succ (mem_range.mp hi)), block_diag]

theorem inverse_bounded (L : F →L[ℝ] G →L[ℝ] H) {A : Family ι E F}
    {B : ι → H →L[ℝ] G} (hA : BoundedCoeff l A) (hB : B =O[l] fun _ => (1 : ℝ)) (c : H) :
    BoundedCoeff l (inverse L A B c) := by
  intro n
  unfold inverse
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      simp only [solve]
      have hm := ((ContinuousLinearMap.apply ℝ G c).isBigO_comp _ l).trans hB
      refine (IsBigO.of_norm_le (fun t => ?_)).trans hm.norm_left
      simp
    | succ n =>
      let U (i : ℕ) (t : ι) : E [×n+1]→L[ℝ] H :=
        if hi : i ≤ n then block L (show i+1+(n-i) = n+1 by omega)
          (A t (i+1)) (solve L (A t) (B t) c (n-i)) else 0
      have hu : (fun t => ∑ i ∈ range (n+1), U i t) =O[l] fun _ => (1 : ℝ) := by
        refine IsBigO.fun_sum (A := U) fun i hi => ?_
        have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
        simp only [U, dite_eq_left hi']
        refine (IsBigO.of_norm_le fun t => block_bound L (show i+1+(n-i) = n+1 by omega)
          (A t (i+1)) (solve L (A t) (B t) c (n-i))).trans ?_
        simpa only [one_mul] using (((hA (i+1)).norm_left.const_mul_left ‖L‖).mul
          (ih (n-i) (by omega)).norm_left)
      have hv : (fun t => ‖B t‖ * ‖∑ i ∈ range (n+1), U i t‖) =O[l] fun _ => (1 : ℝ) := by
        simpa only [one_mul] using hB.norm_left.mul hu.norm_left
      refine (IsBigO.of_norm_le fun t => ?_).trans hv
      rw [solve, norm_neg]
      exact (B t).norm_compContinuousMultilinearMap_le _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series
end
