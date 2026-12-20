module

public import ONModel3D.StatisticalMechanics.LeeYang.Nearby
public import ONModel3D.StatisticalMechanics.LeeYang.Variation
public import ONModel3D.StatisticalMechanics.LeeYang.Residue
public import ONModel3D.StatisticalMechanics.LeeYang.Cluster
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! A quadratic bound for the sum of the cluster weights controls each root
near zero. Their product gives the order of vanishing in continuity/cone-heat.md,
lines 45–47. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open Filter Polynomial
open scoped Topology

variable {d k : ℕ} {p h : ℝ[X]} {B : ℝ[X][X]}

private theorem factor_root {s : Fin d → ℝ} (he : p = ∏ i, (X - C (s i))) (i : Fin d) :
    p.IsRoot (s i) := by
  rw [he, isRoot_prod]
  exact ⟨i, Finset.mem_univ _, by simp⟩

private theorem card_zero_factors (hh : h.Monic) (hn : h.eval 0 ≠ 0)
    (he : p = X^k * h) {r : Fin d → ℝ} (hr : p = ∏ i, (X - C (r i))) :
    (Finset.univ.filter fun i => 0 = r i).card = k := by
  have hm : p.rootMultiplicity 0 = k := by
    rw [he, mul_comm]
    simpa only [map_zero, sub_zero, rootMultiplicity_eq_zero (show ¬h.IsRoot 0 from hn),
      zero_add] using rootMultiplicity_mul_X_sub_C_pow (a := 0) (n := k) hh.ne_zero
  have hroots : p.roots = Finset.univ.val.map r := by
    rw [hr]
    simpa only [Multiset.map_map, Function.comp_def, Finset.prod_map_val] using
      roots_multiset_prod_X_sub_C (Finset.univ.val.map r)
  rw [← count_roots, hroots, Multiset.count_eq_card_filter_eq,
    Multiset.filter_map, Multiset.card_map] at hm
  exact hm

private theorem small_factor_le (hp : p.Monic) (hs : p.Splits) (hd : p.natDegree = d)
    {C₀ t m x : ℝ} (hc : 0 ≤ C₀) (hm : 0 < m) (hx : p.IsRoot x) (hl : m ≤ |h.eval x|)
    (hS : rootSum d (clusterWeight h) p ≤ C₀ * t^2) :
    |x| ≤ (Real.sqrt C₀ / m) * |t| := by
  have hnn (y : ℝ) : 0 ≤ (clusterWeight h).eval y := by
    rw [clusterWeight, eval_mul, eval_pow, eval_X, eval_pow]
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hbound := (rootSum_ge_of_mem hp hs hd hnn ((mem_roots hp.ne_zero).mpr hx)).trans hS
  rw [clusterWeight, eval_mul, eval_pow, eval_X, eval_pow, ← mul_pow] at hbound
  have ha := Real.sqrt_le_sqrt hbound
  rw [Real.sqrt_sq_eq_abs, abs_mul, Real.sqrt_mul hc, Real.sqrt_sq_eq_abs] at ha
  rw [div_mul_eq_mul_div, le_div_iff₀ hm]
  exact (mul_le_mul_of_nonneg_left hl (abs_nonneg x)).trans ha

private theorem bound_product {r s : Fin d → ℝ} {M t : ℝ}
    (hk : (Finset.univ.filter fun i => 0 = r i).card = k)
    (hs : p = ∏ i, (X - C (s i)))
    (hle : ∀ i, |s i| ≤ M * (if 0 = r i then |t| else 1)) :
    |p.eval 0| ≤ M^d * |t|^k := by
  rw [hs, eval_prod, Finset.abs_prod]
  simp only [eval_sub, eval_X, eval_C, zero_sub, abs_neg]
  refine (Finset.prod_le_prod₀ (fun i _ => abs_nonneg (s i)) (fun i _ => hle i)).trans_eq ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_ite, Finset.prod_const, hk, Finset.prod_const_one, mul_one]

theorem small_value (hb : B.Monic) (hh : h.Monic) (hn : h.eval 0 ≠ 0)
    (he : specialize B 0 = X^k * h) (hs : ∀ t : ℝ, (specialize B t).Splits)
    (hS : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝 0,
      rootSum B.natDegree (clusterWeight h) (specialize B t) ≤ C * t^2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝 0, |(specialize B t).eval 0| ≤ C * |t|^k := by
  obtain ⟨R, hR, hsum⟩ := hS
  let m := |h.eval 0| / 2
  have hm : 0 < m := half_pos (abs_pos.mpr hn)
  have hl : ∀ᶠ x in 𝓝 0, m < |h.eval x| :=
    (h.continuous.abs.tendsto 0).eventually_const_lt (half_lt_self (abs_pos.mpr hn))
  obtain ⟨δ, hδ, hl⟩ := Metric.eventually_nhds_iff.mp hl
  have hmon (t : ℝ) : (specialize B t).Monic := hb.map (evalRingHom t)
  have hdeg (t : ℝ) : (specialize B t).natDegree = B.natDegree :=
    hb.natDegree_map (evalRingHom t)
  have ht (i : ℕ) : Tendsto (fun t => (specialize B t).coeff i) (𝓝 0)
      (𝓝 ((specialize B 0).coeff i)) := by
    simp only [coeff_specialize]
    exact (B.coeff i).continuous.tendsto 0
  have hclose := eventually_roots_close (hmon 0) (hs 0) (hdeg 0)
    (Eventually.of_forall fun t => ⟨hmon t, hs t, hdeg t⟩) ht hδ
  let M := max (Real.sqrt R / m) ((specialize B 0).cauchyBound + δ : ℝ)
  have hM : 0 ≤ M := (div_nonneg (Real.sqrt_nonneg _) hm.le).trans (le_max_left _ _)
  refine ⟨M^B.natDegree, pow_nonneg hM _, ?_⟩
  filter_upwards [hclose, hsum] with t hc ht'
  obtain ⟨r, s, hr, hs', hpair⟩ := hc
  refine bound_product (card_zero_factors hh hn he hr) hs' fun i => ?_
  by_cases hi : 0 = r i
  · rw [ite_eq_left hi]
    have hi' : dist (s i) 0 < δ := by
      rw [Real.dist_eq, abs_sub_comm, hi]
      exact hpair i
    exact (small_factor_le (hmon t) (hs t) (hdeg t) hR hm (factor_root hs' i)
      (hl hi').le ht').trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg t))
  · rw [ite_eq_right hi, mul_one]
    have hr' : |r i| ≤ (specialize B 0).cauchyBound := by
      rw [← Real.norm_eq_abs]
      exact NNReal.coe_le_coe.mpr ((factor_root hr i).norm_lt_cauchyBound (hmon 0).ne_zero).le
    refine le_trans ?_ (le_max_right _ _)
    calc
      |s i| = |r i - (r i - s i)| := by rw [sub_sub_cancel]
      _ ≤ |r i| + |r i - s i| := abs_sub _ _
      _ ≤ _ := add_le_add hr' (hpair i).le

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
end
