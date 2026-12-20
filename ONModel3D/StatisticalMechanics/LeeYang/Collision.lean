module

public import ONModel3D.StatisticalMechanics.LeeYang.Variation
public import ONModel3D.StatisticalMechanics.LeeYang.Residue
public import ONModel3D.StatisticalMechanics.LeeYang.Cluster
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! A root sum at a collision of real roots, continuity/cone-heat.md,
lines 72–87. Monic division makes the sum polynomial in the parameter.
Its sign on the left controls its first variation at zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open Filter Polynomial
open scoped Topology

variable {B : ℝ[X][X]} {n : ℕ} {h : ℝ[X]}

def sumPolynomial (d : ℕ) (Φ : ℝ[X]) (B : ℝ[X][X]) : ℝ[X] :=
  ((Φ.map C * B.derivative) %ₘ B).coeff (d-1)

private theorem specialize_constant (Φ : ℝ[X]) (t : ℝ) :
    specialize (Φ.map C) t = Φ := by
  ext i
  rw [coeff_specialize, coeff_map, eval_C]

private theorem specialize_product (Φ : ℝ[X]) (B : ℝ[X][X]) (t : ℝ) :
    specialize (Φ.map C * B.derivative) t = Φ * (specialize B t).derivative := by
  have he := specialize_constant Φ t
  unfold specialize at he ⊢
  rw [Polynomial.map_mul, derivative_map, he]

theorem eval_sumPolynomial (d : ℕ) (Φ : ℝ[X]) (hb : B.Monic) (t : ℝ) :
    (sumPolynomial d Φ B).eval t = rootSum d Φ (specialize B t) := by
  have he : specialize ((Φ.map C * B.derivative) %ₘ B) t =
      specialize (Φ.map C * B.derivative) t %ₘ specialize B t :=
    map_modByMonic (evalRingHom t) hb
  rw [sumPolynomial, ← coeff_specialize, he, specialize_product, rootSum]

theorem sumPolynomial_zero (hh : h.Monic) (hb : B.Monic)
    (he : specialize B 0 = clusterBase n h) (d : ℕ) :
    (sumPolynomial d (clusterWeight h) B).eval 0 = 0 := by
  have hm : (clusterBase n h).Monic := (monic_X_pow _).mul hh
  rw [eval_sumPolynomial d _ hb, he, rootSum, cluster_base, mul_self_modByMonic hm, coeff_zero]

theorem sumPolynomial_one (hh : h.Monic) (hb : B.Monic)
    (he : specialize B 0 = clusterBase n h) (hd : X^n ∣ variation B) :
    (sumPolynomial (n+2+h.natDegree) (clusterWeight h) B).coeff 1 =
      -2 * h.eval 0 * (variation B).coeff n := by
  have hm : (clusterBase n h).Monic := (monic_X_pow _).mul hh
  have hq : specialize ((clusterWeight h).map C * B.derivative /ₘ B) 0 =
      clusterQuotient n h := by
    have ht : specialize ((clusterWeight h).map C * B.derivative /ₘ B) 0 =
        specialize ((clusterWeight h).map C * B.derivative) 0 /ₘ specialize B 0 :=
      map_divByMonic (evalRingHom (0:ℝ)) hb
    rw [ht, specialize_product, he, cluster_base, mul_comm, mul_divByMonic_cancel_left _ hm]
  rw [sumPolynomial, ← coeff_variation, variation_remainder _ _ hb, variation_mul,
    variation_map_C, zero_mul, zero_add, specialize_constant, variation_derivative, hq, he,
    show n+2+h.natDegree-1 = n+1+h.natDegree by omega]
  exact cluster_coeff n hh _ hd

private theorem coeff_one_nonpos (p : ℝ[X]) (h0 : p.eval 0 = 0)
    (hp : ∀ᶠ t in 𝓝[<] (0:ℝ), 0 ≤ p.eval t) : p.coeff 1 ≤ 0 := by
  have hd := (p.hasDerivAt 0).tendsto_slope_zero.mono_left (nhdsLT_le_nhdsNE 0)
  have he : p.derivative.eval 0 = p.coeff 1 := by
    rw [← coeff_zero_eq_eval_zero, coeff_derivative]
    simp
  rw [← he]
  refine le_of_tendsto hd ?_
  filter_upwards [hp, self_mem_nhdsWithin] with t ht ht'
  rw [zero_add, h0, sub_zero, smul_eq_mul]
  exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr (show t < 0 from ht').le) ht

theorem no_collision (hh : h.Monic) (hb : B.Monic)
    (he : specialize B 0 = clusterBase n h) (hd : X^n ∣ variation B)
    (hs : ∀ᶠ t in 𝓝[<] (0:ℝ), (specialize B t).Splits) :
    -2 * h.eval 0 * (variation B).coeff n ≤ 0 := by
  rw [← sumPolynomial_one hh hb he hd]
  refine coeff_one_nonpos _ (sumPolynomial_zero hh hb he _) ?_
  filter_upwards [hs] with t ht
  have hm : (specialize B t).Monic := hb.map (evalRingHom t)
  have hdeg : (specialize B t).natDegree = n+2+h.natDegree := by
    have hdeg' : (specialize B t).natDegree = (specialize B 0).natDegree :=
      (hb.natDegree_map _).trans (hb.natDegree_map _).symm
    rw [hdeg', he, clusterBase, natDegree_X_pow_mul _ hh.ne_zero, Nat.add_comm h.natDegree]
  rw [eval_sumPolynomial _ _ hb]
  refine rootSum_nonneg hm ht hdeg fun x => ?_
  rw [clusterWeight, eval_mul, eval_pow, eval_pow]
  exact mul_nonneg (sq_nonneg _) (sq_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
end
end
