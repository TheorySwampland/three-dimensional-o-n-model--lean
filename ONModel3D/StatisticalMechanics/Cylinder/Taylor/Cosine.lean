module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The error in the three cosine factors has a fixed sign. It is at
most the quadratic term everywhere, and at most twice its square. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Taylor

open Real

private theorem single (t : ℝ) : cos t - (1 - t^2/2) ≤ 2 * (t^2/2)^2 := by
  by_cases h : |t| ≤ 1
  · have h₁ := (le_abs_self _).trans (cos_bound h)
    rw [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ t^4)] at h₁
    linarith only [h₁, show 0 ≤ t^4 by positivity]
  have h₁ : 1 ≤ t^2 := by
    rw [← sq_abs]
    exact one_le_pow₀ (le_of_not_ge h)
  nlinarith only [cos_le_one t, mul_le_mul_of_nonneg_left h₁ (sq_nonneg t)]

private theorem combine {a b x y : ℝ} (ha : a ≤ 1) (hb : b ≤ 1)
    (h₁ : 0 ≤ a - (1-x) ∧ a - (1-x) ≤ 2*x^2)
    (h₂ : 0 ≤ b - (1-y) ∧ b - (1-y) ≤ 2*y^2) :
    0 ≤ a*b - (1-(x+y)) ∧ a*b - (1-(x+y)) ≤ 2*(x+y)^2 := by
  have hp := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
  have hq : (1-a)*(1-b) ≤ x*y :=
    mul_le_mul (by linarith only [h₁.1]) (by linarith only [h₂.1]) (sub_nonneg.mpr hb)
      (by linarith only [ha,h₁.1])
  constructor
  · linarith only [h₁.1,h₂.1,hp]
  nlinarith only [h₁.2,h₂.2,hp,hq]

private theorem product_le (θ : Fin 3 → ℝ) (s : Finset (Fin 3)) :
    (∏ i ∈ s, cos (θ i)) ≤ 1 := by
  refine (le_abs_self _).trans ?_
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => abs_cos_le_one _

private theorem product (θ : Fin 3 → ℝ) (s : Finset (Fin 3)) :
    0 ≤ (∏ i ∈ s, cos (θ i)) - (1 - (∑ i ∈ s, θ i ^ 2)/2) ∧
      (∏ i ∈ s, cos (θ i)) - (1 - (∑ i ∈ s, θ i ^ 2)/2) ≤
        2 * ((∑ i ∈ s, θ i ^ 2)/2)^2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, add_div]
    exact combine (cos_le_one _) (product_le θ s)
      ⟨sub_nonneg.mpr one_sub_sq_div_two_le_cos, single _⟩ ih

theorem cosine (θ : Fin 3 → ℝ) :
    let Q := (∑ i, θ i ^ 2)/2
    |(1 - ∏ i, cos (θ i)) - Q| ≤ Q ∧
      |(1 - ∏ i, cos (θ i)) - Q| ≤ 2*Q^2 := by
  have hp := product θ Finset.univ
  dsimp only
  rw [abs_of_nonpos (by linarith only [hp.1])]
  constructor
  · linarith only [product_le θ Finset.univ]
  linarith only [hp.2]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Taylor
