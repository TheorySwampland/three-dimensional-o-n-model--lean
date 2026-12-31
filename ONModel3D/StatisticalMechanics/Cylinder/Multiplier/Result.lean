module

public import ONModel3D.StatisticalMechanics.Cylinder.Multiplier.Expansion
public import ONModel3D.StatisticalMechanics.Cylinder.Multiplier.Bound
public import ONModel3D.StatisticalMechanics.Cylinder.Multiplier.Pair
import Mathlib.Tactic

/-! Summation of the two cross pairings and of the fourth cumulant errors against the nonnegative cube multiplier. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Multiplier

open Shape
open scoped ComplexConjugate
open MeasureTheory ProbabilityTheory Finset

variable {N L : ℕ+} {β ρ m t : ℝ} {r : ℕ} [NeZero r] {n : ℕ}

private theorem cov_U_left (β ρ m t : ℝ) (hn : 0 < n)
    {X : (Box L r → Spin N) → ℝ} (hX : Continuous X) :
    covariance (U N L β ρ m r t n) X (ensemble N L β ρ m r t) =
      ∑ i : Fin N, ∑ p : Box L r, W L r n p *
        covariance (F N L β ρ m r t i p) X (ensemble N L β ρ m r t) := by
  have hx : MemLp X 2 (ensemble N L β ρ m r t) :=
    hX.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hc (i : Fin N) (p : Box L r) :
      Continuous (fun σ => W L r n p * F N L β ρ m r t i p σ) :=
    (continuous_F β ρ m t i p).const_mul _
  have hi (i : Fin N) : MemLp (fun σ => ∑ p : Box L r, W L r n p * F N L β ρ m r t i p σ)
      2 (ensemble N L β ρ m r t) :=
    (continuous_finsetSum _ (fun p _ => hc i p)).memLp_of_hasCompactSupport (.of_compactSpace _)
  rw [U_sum _ _ _ _ _ _ _ hn, covariance_fun_sum_left hi hx]
  refine sum_congr rfl fun i _ => ?_
  rw [covariance_fun_sum_left (fun p => (hc i p).memLp_of_hasCompactSupport
    (.of_compactSpace _)) hx]
  exact sum_congr rfl fun p _ => covariance_const_mul_left _

private theorem weighted_error (hn : 0 < n) (hL : n ≤ L.val)
    {f g : Fin N → Box L r → ℝ} {E : ℝ} (h : ∀ i p, |f i p - g i p| ≤ E) :
    |(∑ i, ∑ p, W L r n p * f i p) - ∑ i, ∑ p, W L r n p * g i p| ≤
      E * ((N.val : ℝ) * (volume L r / (n : ℝ) ^ 3)) := by
  simp only [← sum_sub_distrib, ← mul_sub]
  have he (i : Fin N) : |∑ p, W L r n p * (f i p - g i p)| ≤
      volume L r / (n : ℝ) ^ 3 * E := by
    rw [← sum_W r hn hL, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
    rw [abs_mul, abs_of_nonneg (W_nonneg n p)]
    exact mul_le_mul_of_nonneg_left (h i p) (W_nonneg n p)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => he i).trans_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem sum_cross (n : ℕ) (i : Fin N) (p : Box L r) (a : ℝ) :
    ∑ j, ∑ q, W L r n q * cross i j p q a = 2 * W L r n p * a ^ 2 := by
  rw [sum_eq_single i]
  · have he (q : Box L r) : p = -q ↔ -p = q := neg_eq_iff_eq_neg.symm
    simp only [cross, true_and, he, mul_add, mul_ite, mul_zero, sum_add_distrib, sum_ite_eq,
      mem_univ, ite_true, W_neg]
    ring
  · intro j _ hj
    simp [cross, Ne.symm hj]
  exact fun h => (h (mem_univ _)).elim

variable {B : ℝ}
  (hB : ∀ (i j : Fin N) (f g : Box L r → ℝ), (∀ x, |f x| ≤ 1) → (∀ x, |g x| ≤ 1) →
    |fourth (ensemble N L β ρ m r t) (projection i f) (projection j g)| ≤ B)
include hB

theorem cov_U_F (hn : 0 < n) (hL : n ≤ L.val) (i : Fin N) (p : Box L r) :
    |covariance (U N L β ρ m r t n) (F N L β ρ m r t i p) (ensemble N L β ρ m r t) -
      2 * W L r n p * spectrum N L β ρ m r t i (represent L r p) ^ 2| ≤
      4 * B / volume L r ^ 2 * ((N.val : ℝ) * (volume L r / (n : ℝ) ^ 3)) := by
  rw [cov_U_left β ρ m t hn (continuous_F β ρ m t i p), ← sum_cross]
  refine weighted_error hn hL fun j q => ?_
  rw [covariance_comm]
  exact cov_F_F hB i j p q

theorem var_U (hn : 0 < n) (hL : n ≤ L.val) :
    |variance (U N L β ρ m r t n) (ensemble N L β ρ m r t) -
      2 * (∑ i : Fin N, ∑ p : Box L r, W L r n p ^ 2 *
        spectrum N L β ρ m r t i (represent L r p) ^ 2)| ≤
      4 * B / volume L r ^ 2 * ((N.val : ℝ) * (volume L r / (n : ℝ) ^ 3)) ^ 2 := by
  have hu := continuous_U N L β ρ m r t n
  rw [← covariance_self hu.measurable.aemeasurable, cov_U_left β ρ m t hn hu,
    sq ((N.val : ℝ) * _), ← mul_assoc (4 * B / _)]
  have he (w x : ℝ) : 2 * (w ^ 2 * x ^ 2) = w * (2 * w * x ^ 2) := by ring
  simp only [Finset.mul_sum, he]
  refine weighted_error hn hL fun i p => ?_
  rw [covariance_comm]
  exact cov_U_F hB hn hL i p

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Multiplier
end
