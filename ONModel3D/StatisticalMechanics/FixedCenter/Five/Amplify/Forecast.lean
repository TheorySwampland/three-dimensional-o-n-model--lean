module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify.Gradient
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify.Cost
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Prediction

/-! The last Gaussian scale. Up to a cutoff on the number of visits, the
velocity error costs its squared prediction loss. The remaining visits
are charged to the doubled angular pressure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify

open Finset
open Angular (tail visits)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V}
  {J : E → ℝ} {D b K h ρ : ℝ} {d w g f : V → ℝ}

private theorem velocity_product {x : ℝ} (hb : 0 < b) (hK : 0 ≤ K)
    (hρ : 0 < ρ) (hm : 0 ≤ x) {y : ℝ} (hy : |y| ≤ 4 * h) :
    2 / b * (K + x) * |y| ≤ K / b * (ρ + ρ⁻¹ * y^2) + 8 * h / b * x := by
  have he : 2 * |y| ≤ ρ + ρ⁻¹ * y^2 := by
    rw [← mul_le_mul_iff_right₀ hρ, mul_add, mul_inv_cancel_left₀ hρ.ne']
    nlinarith only [sq_nonneg (ρ - |y|), sq_abs y]
  have hk := mul_le_mul_of_nonneg_left he (div_nonneg hK hb.le)
  have ht := mul_le_mul_of_nonneg_left hy (show 0 ≤ 2 / b * x by positivity)
  simp only [div_eq_mul_inv] at hk ht ⊢
  linarith only [hk, ht]

theorem velocity_le (hn : Network u v J D) (t : E → ℝ) (hb : 0 < b) (B : Finset V)
    (hw : w ∈ Set.Icc 0 d) (hK : 0 ≤ K) (hρ : 0 < ρ) (i : V)
    {x y : ℝ} (hx : |x| ≤ 2 * h) (hy : |y| ≤ 2 * h) :
    |G u v J t b d B w i * (x-y)| ≤
      K / b * (ρ + ρ⁻¹ * (x-y)^2) + 8 * h / b * tail u v J t (raised B d w) i K := by
  have hm := raised_mem B hw
  have hz := Angular.visits_le_tail hn t hm.1 i hK
  rw [abs_mul, abs_of_nonneg (G_nonneg hn t hb B hw i)]
  refine (mul_le_mul_of_nonneg_right ((G_le hn t hb B hw i).trans
    (mul_le_mul_of_nonneg_left hz (by positivity))) (abs_nonneg _)).trans ?_
  exact velocity_product hb hK hρ (Angular.tail_nonneg hn t hm.1 i K)
    ((abs_sub _ _).trans (by linarith only [hx,hy]))

theorem fine_point (hn : Network u v J D) (hd : Split.Box d) (t : E → ℝ)
    (hb : 0 < b) (B : Finset V) (L : ℝ) (hw : w ∈ Set.Icc 0 d) (hK : 0 ≤ K)
    (hρ : 0 < ρ) (hh : 0 ≤ h) (hg : ∀ i, |g i| ≤ 2 * h) (hf : ∀ i, |f i| ≤ 2 * h) :
    |∑ i, G u v J t b d B w i * (g i - f i)| ≤
      K / b * (ρ * Fintype.card V + ρ⁻¹ * Heat.squareError g f) +
        4 * h / b * (budget u v J t d B L w +
          Real.exp (Angular.price D 3) * Fintype.card V * Real.exp (-K)) := by
  have hm := raised_mem B hw
  have ht := (Angular.tail_cost hn t (w := raised B d w) ⟨hm.1, hm.2.trans hd.small⟩ K).trans
    (add_le_add (raised_gain_le hn t B L hw) le_rfl)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ =>
    velocity_le hn t hb B hw hK hρ i (hg i) (hf i)).trans ?_)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
    mul_comm _ ρ, ← mul_sum, Heat.squareError]
  refine add_le_add le_rfl ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (show 0 ≤ 4 * h / b by positivity))
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify
end
