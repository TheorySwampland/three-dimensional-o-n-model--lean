module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Fill.Price
import Mathlib.Tactic

/-! Sum the exchange and Gaussian density costs on the affected edges.
The density of the discarded centers is carried on the second
coordinate of the paired replacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Fill

open MeasureTheory Finset
open Four.Stream
open LeeYang (prior)
open scoped ENNReal

variable {N : ℕ+} {V E : Type} [DecidableEq V] [DecidableEq E]
  {G : Graph N V E} {I : Finset E} {β K R Δ : ℝ} {m : ℕ}

open scoped InnerProductSpace

variable [Fintype E]

theorem exchange_le (G : Graph N V E) (I : Finset E) (x y : Base N V E) :
    G.H x.1 ≤ 2 * G.β * (touched G I).card + G.H (replace G I x y).1 := by
  let f (σ : V → Spin N) (e : E) := G.β * ⟪(σ (G.u e)).val,(σ (G.v e)).val⟫_ℝ
  have hb (σ : V → Spin N) (e : E) : |f σ e| ≤ G.β := by
    unfold f
    rw [abs_mul, abs_of_pos G.pos]
    refine mul_le_of_le_one_right G.pos.le ?_
    simpa only [norm_eq_of_mem_sphere, mul_one] using
      abs_real_inner_le_norm (σ (G.u e)).val (σ (G.v e)).val
  have h (e : E) : f x.1 e ≤ (if e ∈ touched G I then 2 * G.β else 0) +
      f (replace G I x y).1 e := by
    by_cases he : e ∈ touched G I
    · rw [ite_eq_left he]
      linarith only [(abs_le.mp (hb x.1 e)).2, (abs_le.mp (hb (replace G I x y).1 e)).1]
    obtain ⟨hu,hv⟩ := not_or.mp (mt (mem_touched G I e).mpr he)
    simp only [ite_eq_right he, zero_add, f, replace, piecewise_eq_of_notMem _ _ _ hu,
      piecewise_eq_of_notMem _ _ _ hv, le_refl]
  refine (sum_le_sum (s := univ) fun e _ => h e).trans_eq ?_
  rw [sum_add_distrib, sum_ite_mem univ (touched G I) (fun _ => 2 * G.β),
    univ_inter, sum_const, nsmul_eq_mul, mul_comm]
  rfl

variable [Fintype V]

theorem spinWeight_le (G : Graph N V E) (I : Finset E) (x y : Base N V E) :
    spinWeight G x.1 ≤ Real.exp (2 * G.β * (touched G I).card) * spinWeight G (replace G I x y).1 := by
  rw [spinWeight, spinWeight, ← mul_div_assoc, ← Real.exp_add]
  exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (exchange_le G I x y))
    (LeeYang.partition_pos G.continuous_H).le

theorem density_le (G : Graph N V E) (I : Finset E) (hK : 1 ≤ K) (x y : Base N V E)
    (hx : Keep K I x) (hy : weight G.β K I y.2 ≠ 0) :
    density G x ≤
      Real.exp (2 * G.β * (touched G I).card + (centers (touched G I)).card * price G.β K) *
        density G (replace G I x y) * spare G I (replace G I y x) := by
  have hp := prod_le_prod₀ (s := univ) (fun j _ => (likelihood_pos G.pos (G.μ x.1 j) (x.2 j)).le)
    (fun j _ => likelihood_replace G I hK x y hx hy j)
  rw [prod_mul_distrib, prod_mul_distrib, ← Real.exp_sum,
    sum_ite_mem univ (centers (touched G I)) (fun _ => price G.β K), univ_inter,
    sum_const, nsmul_eq_mul, prod_ite_mem, univ_inter] at hp
  have hu : 0 ≤ spinWeight G x.1 := div_nonneg (Real.exp_pos _).le
    (LeeYang.partition_pos G.continuous_H).le
  refine (mul_le_mul (spinWeight_le G I x y) hp
    (prod_nonneg fun _ _ => (likelihood_pos G.pos _ _).le)
    (hu.trans (spinWeight_le G I x y))).trans_eq ?_
  rw [Real.exp_add, density, spare]
  ring

omit [Fintype V] in
theorem budget_le (hd : Degree G) (I : Finset E) (hK : 1 ≤ K) :
    2 * G.β * (touched G I).card + (centers (touched G I)).card * price G.β K +
      2 * |Real.log (mass G.β (1/2))| * I.card + 8 * I.card ≤
    cost G.β * (1 + K) * I.card := by
  have hβ := G.pos
  have ht : ((touched G I).card : ℝ) ≤ 12 * I.card := by exact_mod_cast card_touched hd I
  have hK0 := zero_le_one.trans hK
  have hb : 0 ≤ price G.β K := by unfold price; positivity
  rw [card_centers]
  push_cast
  have h1 := mul_le_mul_of_nonneg_left ht (show 0 ≤ 2 * G.β by positivity)
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht zero_le_two) hb
  have h3 : 0 ≤ K * I.card * (24 * G.β + 2 * |Real.log (mass G.β (1/2))| + 8) := by positivity
  unfold cost
  unfold price at h2 ⊢
  linarith only [h1,h2,h3]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Fill
end
