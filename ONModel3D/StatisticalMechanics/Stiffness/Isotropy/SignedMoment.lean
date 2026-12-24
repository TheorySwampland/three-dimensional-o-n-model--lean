module

public import NonzeroQFT.HankelSpectrum
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Module

/-! A bounded sequence with one positive Hankel form is a moment sequence on
[-1,1]. No sign is available for the once-shifted form, as happens for planes
through lattice sites only. The affine image of the variable has two positive
forms and reduces the claim to the Hausdorff problem on [0,1]. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Isotropy

open MeasureTheory Polynomial
open ConstructiveQFT.Model.Ising3D.ScalingLimit (HankelPositive)

private def functional (a : ℕ → ℝ) : ℝ[X] →ₗ[ℝ] ℝ := (Polynomial.basisMonomials ℝ).constr ℝ a

private theorem functional_X (a : ℕ → ℝ) (n : ℕ) : functional a (X^n) = a n := by
  have := (Polynomial.basisMonomials ℝ).constr_basis ℝ a n
  unfold functional
  simpa only [Polynomial.coe_basisMonomials, Polynomial.monomial_one_right_eq_X_pow] using this

/-- Positivity of all finite real forms of the unshifted Hankel matrix. -/
def HankelForm (a : ℕ → ℝ) : Prop :=
  ∀ (N : ℕ) (c : Fin N → ℝ), 0 ≤ ∑ i, ∑ j, c i * c j * a (i.val + j.val)

variable {a : ℕ → ℝ}

private theorem functional_sq (h : HankelForm a) (p : ℝ[X]) : 0 ≤ functional a (p * p) := by
  refine (h (p.natDegree + 1) fun i => p.coeff i).trans_eq ?_
  have hp : p = ∑ i : Fin (p.natDegree + 1), p.coeff i • (X : ℝ[X])^(i.val) := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow, Finset.sum_range]
    simp only [Polynomial.smul_eq_C_mul]
  conv_rhs => rw [hp]
  simp only [Finset.sum_mul_sum, map_sum, smul_mul_smul_comm, map_smul, ← pow_add,
    functional_X, smul_eq_mul]

private theorem functional_family (h : HankelForm a) (p : ℝ[X]) {ι : Type} [Fintype ι]
    (q : ι → ℝ[X]) (c : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * functional a (q i * q j * (p * p)) := by
  refine (functional_sq h (∑ i, c i • (q i * p))).trans_eq ?_
  simp only [Finset.sum_mul_sum, map_sum, smul_mul_smul_comm, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_mul_mul_comm]

private theorem functional_bound (hb : ∃ C : ℝ, ∀ n, |a n| ≤ C) (q : ℝ[X]) :
    ∃ C : ℝ, ∀ n, |functional a (X^n * q)| ≤ C := by
  obtain ⟨C, hC⟩ := hb
  refine ⟨∑ i ∈ Finset.range (q.natDegree + 1), |q.coeff i| * C, fun n => ?_⟩
  have hq : X^n * q = ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i • (X : ℝ[X])^(n + i) := by
    conv_lhs => rw [q.as_sum_range_C_mul_X_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.smul_eq_C_mul, pow_add]
    ring
  rw [hq, map_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_smul, functional_X, smul_eq_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _)

/-- Multiplication by the variable is a contraction for a bounded sequence. -/
private theorem functional_contract (h : HankelForm a) (hb : ∃ C : ℝ, ∀ n, |a n| ≤ C) (p : ℝ[X]) :
    0 ≤ functional a ((1 + X) * (p * p)) := by
  let e (n : ℕ) := functional a (X^(2 * n) * (p * p))
  have he : HankelPositive e := by
    intro ι _ d c n
    refine (functional_family h p (fun i => X^(n + 2 * d i)) c).trans_eq ?_
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← pow_add]
    congr 4
    omega
  have hbe : ∃ C : ℝ, ∀ n, |e n| ≤ C := by
    obtain ⟨C, hC⟩ := functional_bound hb (p * p)
    exact ⟨C, fun n => hC _⟩
  have h₁ := he.completeMonotone hbe 1 0
  have h₂ := functional_sq h (p + X * p)
  have e₀ : e 0 = functional a (p * p) := by simp [e]
  have e₁ : e 1 = functional a (X * p * (X * p)) := by
    simp only [e]
    congr 1
    ring
  have e₂ : (p + X * p) * (p + X * p) =
      p * p + (2:ℝ) • (X * (p * p)) + X * p * (X * p) := by
    rw [Polynomial.smul_eq_C_mul, map_ofNat]
    ring
  have e₃ : (1 + X) * (p * p) = p * p + X * (p * p) := by ring
  change 0 ≤ e 0 - e 1 at h₁
  rw [e₀, e₁] at h₁
  rw [e₂, map_add, map_add, map_smul, smul_eq_mul] at h₂
  rw [e₃, map_add]
  linarith

private def shift : ℝ[X] := (1/2 : ℝ) • (1 + X)

private theorem hankel_shift (h : HankelForm a) (hb : ∃ C : ℝ, ∀ n, |a n| ≤ C) :
    HankelPositive fun n => functional a (shift^n) := by
  intro ι _ d c n
  have hs := functional_contract h hb (∑ i, c i • shift^(n / 2 + d i))
  have hq := functional_sq h (∑ i, c i • shift^(n / 2 + d i))
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · refine hq.trans_eq ?_
    simp only [Finset.sum_mul_sum, map_sum, smul_mul_smul_comm, map_smul, smul_eq_mul, ← pow_add]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 3
    omega
  · refine (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/2) hs).trans_eq ?_
    rw [← smul_eq_mul, ← map_smul, ← smul_mul_assoc]
    change functional a (shift * _) = _
    rw [Finset.sum_mul_sum, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_smul_comm, mul_smul_comm, map_smul, smul_eq_mul, ← pow_add, ← pow_succ']
    congr 3
    omega

private theorem bound_shift (hb : ∃ C : ℝ, ∀ n, |a n| ≤ C) :
    ∃ C : ℝ, ∀ n, |functional a (shift^n)| ≤ C := by
  obtain ⟨C, hC⟩ := hb
  refine ⟨C, fun n => ?_⟩
  have hs : shift^n = (1/2 : ℝ)^n • ∑ m ∈ Finset.range (n + 1), (n.choose m : ℝ) • (X : ℝ[X])^m := by
    rw [shift, smul_pow, add_comm, add_pow]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [one_pow, mul_one, Polynomial.smul_eq_C_mul, mul_comm, map_natCast]
  rw [hs, map_smul, map_sum, smul_eq_mul, abs_mul, abs_of_nonneg (by positivity)]
  have ht : |∑ m ∈ Finset.range (n + 1), functional a ((n.choose m : ℝ) • (X : ℝ[X])^m)| ≤
      2^n * C := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hc : ((2:ℝ)^n) = ∑ m ∈ Finset.range (n + 1), (n.choose m : ℝ) := by
      exact_mod_cast (Nat.sum_range_choose n).symm
    rw [hc, Finset.sum_mul]
    refine Finset.sum_le_sum fun m _ => ?_
    rw [map_smul, functional_X, smul_eq_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hC m) (Nat.cast_nonneg _)
  refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq ?_
  rw [← mul_assoc, ← mul_pow]
  norm_num

/-- Moments on [-1,1], parametrized by the unit interval. -/
theorem exists_signed_moments (h : HankelForm a) (hb : ∃ C : ℝ, ∀ n, |a n| ≤ C) :
    ∃ μ : FiniteMeasure (Set.Icc (0:ℝ) 1), ∀ n : ℕ,
      (∫ t, (2 * (t:ℝ) - 1)^n ∂μ.toMeasure) = a n := by
  obtain ⟨μ, hμ⟩ := (hankel_shift h hb).exists_hausdorff_measure (bound_shift hb)
  refine ⟨μ, fun n => ?_⟩
  have key (q : ℝ[X]) : (∫ t : Set.Icc (0:ℝ) 1, q.eval (t:ℝ) ∂μ.toMeasure) =
      functional a (q.comp shift) := by
    have hi (q : ℝ[X]) : Integrable (fun t : Set.Icc (0:ℝ) 1 => q.eval (t:ℝ)) μ.toMeasure :=
      (q.continuous.comp continuous_subtypeVal).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    induction q using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [Polynomial.eval_add, Polynomial.add_comp, map_add]
      rw [integral_add (hi p) (hi q), hp, hq]
    | monomial m r =>
      simp only [Polynomial.eval_monomial, Polynomial.monomial_comp]
      rw [integral_const_mul, hμ, ← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul]
  have he : ((C 2 * X - 1 : ℝ[X])^n).comp shift = X^n := by
    rw [Polynomial.pow_comp]
    congr 1
    rw [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
      Polynomial.one_comp, shift, Polynomial.smul_eq_C_mul, ← mul_assoc, ← Polynomial.C_mul]
    norm_num
  have := key ((C 2 * X - 1)^n)
  rw [he, functional_X] at this
  simpa using this

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Isotropy
end
