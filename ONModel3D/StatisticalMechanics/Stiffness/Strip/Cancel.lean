module

public import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Sobolev
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A weighted sum with total weight zero is bounded by the energy of a nearby
function, continuity/balance.md (5) and continuity/variable.md section 3. The
function may change much where the weight is small. The nearby function is
compared with its plain average by the Poincaré inequality of first order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip

open QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
variable {a : Site} {m : ℕ} {C : ℝ} {x w u q D e : Site → ℝ}

/-- The sum of the square roots of a product. -/
theorem sum_sqrt_sq_le (Q : Finset Site) (hD : ∀ i, 0 ≤ D i) (he : ∀ i, 0 ≤ e i) :
    (∑ i ∈ Q, √(D i * e i)) ^ 2 ≤ (∑ i ∈ Q, D i) * ∑ i ∈ Q, e i := by
  have h := Real.sum_sqrt_mul_sqrt_le Q hD he
  simp only [← Real.sqrt_mul (hD _)] at h
  refine (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) h 2).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun i _ => hD i),
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => he i)]

/-- The general form, where the total weight is multiplied by the average of the nearby function. -/
theorem cancel_mean_sq_le (hm : 0 < m) (hC : 0 ≤ C) (hD : ∀ i, 0 ≤ D i) (he : ∀ i, 0 ≤ e i)
    (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) (hw : ∀ i, |w i| ≤ 2)
    (hu : ∀ i, x i ^ 2 * (u i - q i) ^ 2 ≤ C * (D i * e i))
    (hq : ∀ f : LatticeBond, (q (target f) - q f.1) ^ 2 ≤ C * (D f.1 * e f.1)) :
    (∑ i ∈ cube a m, x i * w i * u i - mean (cube a m) q * ∑ i ∈ cube a m, x i * w i) ^ 2 ≤
      400 * C * (m:ℝ) ^ 2 * ((∑ i ∈ cube a m, D i) * ∑ i ∈ cube a m, e i) := by
  let Q := cube a m
  let μ := mean Q q
  let T := ∑ i ∈ Q, √(D i * e i)
  have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h1 : ∑ i ∈ Q, x i * |u i - q i| ≤ √C * T := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Real.sqrt_mul hC]
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, sq_abs]
    exact hu i
  have h2 : ∑ f ∈ bondsIn Q, slope q f ≤ 3 * (√C * T) := by
    have h (f : LatticeBond) : slope q f ≤ √C * √(D f.1 * e f.1) := by
      rw [← Real.sqrt_mul hC]
      refine Real.le_sqrt_of_sq_le ?_
      rw [slope, sq_abs]
      exact hq f
    refine (Finset.sum_le_sum fun f _ => h f).trans ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun f _ _ => by positivity).trans_eq ?_
    rw [Finset.sum_product]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    norm_num
    exact .inl rfl
  have h3 := poincare_one hm (a := a) q
  have h4 : ∑ i ∈ Q, x i * w i * u i - μ * ∑ i ∈ Q, x i * w i =
      ∑ i ∈ Q, x i * w i * (u i - q i) + ∑ i ∈ Q, x i * w i * (q i - μ) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h5 : |∑ i ∈ Q, x i * w i * u i - μ * ∑ i ∈ Q, x i * w i| ≤ 20 * m * (√C * T) := by
    rw [h4]
    have b1 : |∑ i ∈ Q, x i * w i * (u i - q i)| ≤ 2 * (√C * T) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine le_trans (Finset.sum_le_sum fun i _ => ?_)
        ((Finset.mul_sum Q (fun i => x i * |u i - q i|) 2).symm.trans_le
          (mul_le_mul_of_nonneg_left h1 zero_le_two))
      rw [abs_mul, abs_mul, abs_of_nonneg (hx i).1]
      have := mul_le_mul_of_nonneg_left (hw i) (mul_nonneg (hx i).1 (abs_nonneg (u i - q i)))
      linarith
    have b2 : |∑ i ∈ Q, x i * w i * (q i - μ)| ≤ 18 * m * (√C * T) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have b3 : ∑ i ∈ Q, |x i * w i * (q i - μ)| ≤ 2 * ∑ i ∈ Q, |q i - μ| := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (hx i).1]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        exact (mul_le_of_le_one_left (abs_nonneg _) (hx i).2).trans (hw i)
      have b4 := mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ 3 * m)
      change ∑ i ∈ Q, |q i - μ| ≤ _ at h3
      linarith
    have b5 := mul_le_mul_of_nonneg_right hm1 (mul_nonneg (Real.sqrt_nonneg C) hT)
    have := abs_add_le (∑ i ∈ Q, x i * w i * (u i - q i)) (∑ i ∈ Q, x i * w i * (q i - μ))
    linarith
  have h6 := pow_le_pow_left₀ (abs_nonneg _) h5 2
  rw [sq_abs, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hC] at h6
  refine h6.trans ?_
  have h7 := mul_le_mul_of_nonneg_left (sum_sqrt_sq_le Q hD he)
    (by positivity : (0:ℝ) ≤ 400 * C * (m:ℝ) ^ 2)
  linarith

theorem cancel_sq_le (hm : 0 < m) (hC : 0 ≤ C) (hD : ∀ i, 0 ≤ D i) (he : ∀ i, 0 ≤ e i)
    (hx : ∀ i, x i ∈ Set.Icc (0:ℝ) 1) (hw : ∀ i, |w i| ≤ 2) (h0 : ∑ i ∈ cube a m, x i * w i = 0)
    (hu : ∀ i, x i ^ 2 * (u i - q i) ^ 2 ≤ C * (D i * e i))
    (hq : ∀ f : LatticeBond, (q (target f) - q f.1) ^ 2 ≤ C * (D f.1 * e f.1)) :
    (∑ i ∈ cube a m, x i * w i * u i) ^ 2 ≤
      400 * C * (m:ℝ) ^ 2 * ((∑ i ∈ cube a m, D i) * ∑ i ∈ cube a m, e i) := by
  have h := cancel_mean_sq_le (a := a) hm hC hD he hx hw hu hq
  rwa [h0, mul_zero, sub_zero] at h

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip
end
