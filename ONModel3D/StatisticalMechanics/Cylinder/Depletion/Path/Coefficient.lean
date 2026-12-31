module

public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Mark
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick.Combine
import Mathlib.Tactic

/-! Coefficients of the partition function in the field strength.
Two more field insertions open a path with one field factor at each
end. This expansion leaves the zero-field sign average at the end of
all the paths, without having to enumerate the closed loops. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Depletion.Path

open Function FixedCenter.Large.Wick

variable {I : Type} [Fintype I] [DecidableEq I]
  {A : I → I → ℝ} {c : I → ℝ}

def coefficient (A : I → I → ℝ) (c : I → ℝ) (n : ℕ) : (I → ℝ) → ℝ :=
  average A fun y => linear c y ^ n / n.factorial

theorem continuous_coefficient (n : ℕ) : Continuous (coefficient A c n) :=
  continuous_average (((continuous_linear c).pow _).div_const _)

theorem coefficient_zero : coefficient A c 0 = partition A := by
  simp [coefficient,partition]

theorem coefficient_one : coefficient A c 1 = fun _ => 0 := by
  funext x
  exact average_odd (fun y => by simp [linear, Finset.sum_neg_distrib]) x

private theorem leg (hs : ∀ i j, A i j = A j i) (c : I → ℝ) (n : ℕ) (i : I) :
    average A (fun y => y i * (linear c y ^ (n+1) / (n+1).factorial)) =
      path A (fun k x => c k * coefficient A c n x) i := by
  let f (y : I → ℝ) := linear c y ^ (n+1) / (n+1).factorial
  have hf : Continuous f := ((continuous_linear c).pow _).div_const _
  refine path_unique (f := fun j => average A (fun y => y j * f y))
    (fun _ => continuous_const.mul (continuous_coefficient _))
    (fun j => continuous_average ((continuous_apply j).mul hf)) (fun j => ?_) i
  let d (y : I → ℝ) := c j * (linear c y ^ n / n.factorial)
  have hd (y : I → ℝ) : HasDerivAt (fun t => f (update y j t)) (d y) (y j) := by
    simpa [monomial, FixedCenter.Large.Wick.slope, f, d] using
      hasDerivAt_monomial (fun _ : Unit => c) c ∅ (n+1) j y
  have h := average_leg hs hf (show Continuous d from continuous_const.mul
    (((continuous_linear c).pow _).div_const _)) j hd
  rw [h]
  congr 1
  funext x
  rw [average_add]
  congr 1
  · exact average_const_mul _ _ _
  simp only [Finset.mul_sum]
  rw [average_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← average_const_mul]
  congr 1
  funext y
  ring

theorem coefficient_succ (hs : ∀ i j, A i j = A j i) (c : I → ℝ) (n : ℕ) :
    coefficient A c (n+2) = fun x => ((n+2:ℕ):ℝ)⁻¹ *
      ∑ i, c i * path A (fun k y => c k * coefficient A c n y) i x := by
  have h (y : I → ℝ) :
      linear c y ^ (n+2) / (n+2).factorial = ((n+2:ℕ):ℝ)⁻¹ *
        ∑ i, c i * (y i * (linear c y ^ (n+1) / (n+1).factorial)) := by
    rw [pow_succ, Nat.factorial_succ (n+1)]
    simp only [← mul_assoc, ← Finset.sum_mul, linear, Nat.cast_mul]
    ring
  funext x
  simp only [coefficient, h]
  rw [average_const_mul, average_sum]
  simp only [average_const_mul, leg hs, coefficient]

theorem coefficient_nonneg (hs : ∀ i j, A i j = A j i) (hA : ∀ i j, 0 ≤ A i j)
    (hc : ∀ i, 0 ≤ c i) (n : ℕ) (x : I → ℝ) : 0 ≤ coefficient A c n x := by
  induction n using Nat.twoStepInduction generalizing x with
  | zero => rw [coefficient_zero]; exact (FixedCenter.Large.Wick.partition_pos x).le
  | one => rw [coefficient_one]
  | more n ih _ =>
    rw [coefficient_succ hs]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => mul_nonneg (hc i)
      (path_nonneg hA (fun k y => mul_nonneg (hc k) (ih y)) i x))

theorem coefficient_sum (A : I → I → ℝ) (c x : I → ℝ) :
    HasSum (fun n => coefficient A c n x) (Sign.mass A c x) := by
  have he : Sign.mass A c x = average A (fun y => Real.exp (linear c y)) x := by
    rw [Sign.mass_eq, FixedCenter.Large.Sign.average_eq]
    simp only [← Real.exp_add, add_comm (linear c _)]
    rfl
  have hs (t : ℝ) : HasSum (fun n : ℕ => t^n / n.factorial) (Real.exp t) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp t
  rw [he]
  unfold coefficient average
  exact (hasSum_sum (s := Finset.univ) fun s _ =>
    (hs (linear c (signed s x))).mul_right (Real.exp (energy A (signed s x)))).div_const _

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Depletion.Path
end
