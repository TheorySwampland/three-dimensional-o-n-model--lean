module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Cost
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The logarithm of a finite sum of exponentials of affine functions. Its curvature
is the variance of the slopes under strictly positive weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Approximation

variable {I : Type} [Fintype I] (a b : I → ℝ)

def total (x : ℝ) := ∑ i, Real.exp (a i * x + b i)

def soft (x : ℝ) := Real.log (total a b x)

private def first (x : ℝ) := ∑ i, a i * Real.exp (a i * x + b i)

private def second (x : ℝ) := ∑ i, a i ^ 2 * Real.exp (a i * x + b i)

omit [Fintype I] in
private theorem basis_deriv (x : ℝ) (i : I) :
    HasDerivAt (fun t => Real.exp (a i * t + b i)) (a i * Real.exp (a i * x + b i)) x := by
  exact (((hasDerivAt_id' x).const_mul (a i)).add_const (b i)).exp.congr_deriv (by ring)

private theorem total_deriv (x : ℝ) : HasDerivAt (total a b) (first a b x) x :=
  HasDerivAt.fun_sum fun i _ => basis_deriv a b x i

private theorem first_deriv (x : ℝ) : HasDerivAt (first a b) (second a b x) x :=
  HasDerivAt.fun_sum fun i _ => ((basis_deriv a b x i).const_mul (a i)).congr_deriv (by ring)

variable [Nonempty I]

theorem total_pos (x : ℝ) : 0 < total a b x :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

theorem soft_contDiff : ContDiff ℝ 2 (soft a b) := by
  have h : ContDiff ℝ 2 (total a b) := ContDiff.sum fun _ _ =>
    ((contDiff_const.mul contDiff_id).add contDiff_const).exp
  exact h.log fun x => (total_pos a b x).ne'

private theorem soft_deriv : deriv (soft a b) = fun x => first a b x / total a b x :=
  funext fun x => ((total_deriv a b x).log (total_pos a b x).ne').deriv

private theorem soft_second (x : ℝ) : deriv (deriv (soft a b)) x =
    second a b x / total a b x - (first a b x / total a b x) ^ 2 := by
  have hp := (total_pos a b x).ne'
  rw [soft_deriv, ((first_deriv a b x).fun_div (total_deriv a b x) hp).deriv]
  field_simp

omit [Nonempty I] in
private theorem centered (x y : ℝ) :
    (∑ i, (a i - y) ^ 2 * Real.exp (a i * x + b i)) =
      second a b x - 2*y*first a b x + y ^ 2 * total a b x := by
  simp only [second, first, total, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem soft_smooth (ha : ∃ i j, a i ≠ a j) : Smooth (soft a b) := by
  refine ⟨soft_contDiff a b, fun x => ?_⟩
  let y := first a b x / total a b x
  have hn : ∃ i, a i ≠ y := by
    obtain ⟨i, j, hij⟩ := ha
    by_contra! h
    exact hij ((h i).trans (h j).symm)
  obtain ⟨i, hi⟩ := hn
  have hpos : 0 < ∑ j, (a j - y) ^ 2 * Real.exp (a j * x + b j) :=
    Finset.sum_pos' (fun _ _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
      ⟨i, Finset.mem_univ _, mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hi)) (Real.exp_pos _)⟩
  have hp := total_pos a b x
  rw [centered] at hpos
  rw [soft_second]
  refine (div_pos hpos hp).trans_eq ?_
  unfold y
  field_simp
  ring

theorem soft_bounds : ∃ H : ℝ, 0 ≤ H ∧ ∀ x, |deriv (soft a b) x| ≤ H ∧
    deriv (deriv (soft a b)) x ≤ H ^ 2 := by
  let H := ∑ i, |a i|
  have hH : 0 ≤ H := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hle (i : I) : |a i| ≤ H :=
    Finset.single_le_sum (f := fun i => |a i|) (fun i _ => abs_nonneg _) (Finset.mem_univ _)
  refine ⟨H, hH, fun x => ⟨?_, ?_⟩⟩
  · have hp := total_pos a b x
    rw [soft_deriv, abs_div, abs_of_pos hp, div_le_iff₀ hp]
    unfold first total
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (hle i) (Real.exp_pos _).le
  · rw [soft_second]
    refine (sub_le_self _ (sq_nonneg _)).trans ((div_le_iff₀ (total_pos a b x)).mpr ?_)
    unfold second total
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hle i) 2

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Approximation
end
