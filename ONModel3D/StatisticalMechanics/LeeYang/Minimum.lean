module

public import ONModel3D.StatisticalMechanics.LeeYang.SmallRoots
public import ONModel3D.StatisticalMechanics.LeeYang.Collision
public import ONModel3D.StatisticalMechanics.LeeYang.Order

/-! The order of the constant coefficient from monic remainders,
continuity/cone-heat.md, lines 91–105 and 124. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open Filter Polynomial
open scoped Topology

variable {B : ℝ[X][X]} {h : ℝ[X]} {k : ℕ}

private theorem cluster_sum_bound (hb : B.Monic) (he : specialize B 0 = X^k * h)
    (hs : ∀ t : ℝ, (specialize B t).Splits) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝 0,
      rootSum B.natDegree (clusterWeight h) (specialize B t) ≤ C * t^2 := by
  have hm (t : ℝ) : (specialize B t).Monic := hb.map (evalRingHom t)
  have hd (t : ℝ) : (specialize B t).natDegree = B.natDegree :=
    hb.natDegree_map (evalRingHom t)
  let S := sumPolynomial B.natDegree (clusterWeight h) B
  have h0 : S.eval 0 = 0 := by
    unfold S
    rw [eval_sumPolynomial _ _ hb, rootSum_eq (hm 0) (hs 0) (hd 0),
      Finset.sum_multiset_map_count]
    refine Finset.sum_eq_zero fun r hr => ?_
    have hz := isRoot_of_mem_roots (Multiset.mem_toFinset.mp hr)
    rw [he, IsRoot.def, eval_mul, eval_pow, eval_X] at hz
    rw [clusterWeight, eval_mul, eval_pow, eval_X, eval_pow]
    rcases mul_eq_zero.mp hz with hx | hx
    · simp [eq_zero_of_pow_eq_zero hx]
    · simp [hx]
  have hn (t : ℝ) : 0 ≤ S.eval t := by
    unfold S
    rw [eval_sumPolynomial _ _ hb]
    refine rootSum_nonneg (hm t) (hs t) (hd t) fun x => ?_
    rw [clusterWeight, eval_mul, eval_pow, eval_pow]
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  simpa only [S, eval_sumPolynomial _ _ hb] using square_bound h0 hn

theorem dvd_constant (hb : B.Monic) (hh : h.Monic) (hn : h.eval 0 ≠ 0)
    (he : specialize B 0 = X^k * h) (hs : ∀ t : ℝ, (specialize B t).Splits) :
    X^k ∣ B.coeff 0 := by
  apply dvd_of_power_bound
  simpa only [← coeff_zero_eq_eval_zero, coeff_specialize] using
    small_value hb hh hn he hs (cluster_sum_bound hb he hs)

theorem dvd_constant_of_dvd (hb : B.Monic) (he : X^k ∣ specialize B 0)
    (hs : ∀ t : ℝ, (specialize B t).Splits) : X^k ∣ B.coeff 0 := by
  have hp : (specialize B 0).Monic := hb.map (evalRingHom 0)
  obtain ⟨q, hq, hn⟩ :=
    (specialize B 0).exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp.ne_zero 0
  have hn' : q.eval 0 ≠ 0 := fun h => hn (dvd_iff_isRoot.mpr h)
  rw [map_zero, sub_zero] at hq
  have hmon := (monic_X_pow _).of_mul_monic_left (hq ▸ hp)
  have hk : k ≤ (specialize B 0).rootMultiplicity 0 :=
    (le_rootMultiplicity_iff hp.ne_zero).mpr (by simpa only [map_zero, sub_zero] using he)
  exact (pow_dvd_pow _ hk).trans (dvd_constant hb hmon hn' hq hs)

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
