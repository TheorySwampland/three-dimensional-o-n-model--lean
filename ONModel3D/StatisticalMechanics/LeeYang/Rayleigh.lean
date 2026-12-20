module

public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The real Rayleigh inequality in two stable directions, as in
continuity/last-axis.md, lines 22–34. Evaluate the first logarithmic
derivative at zero and approach the second origin along the positive
imaginary axis. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open Filter
open scoped Topology

theorem logDeriv_im_nonpos (q : Polynomial ℂ)
    (hq : ∀ s : ℂ, 0 < s.im → q.eval s ≠ 0) (h0 : q.eval 0 ≠ 0) :
    (q.derivative.eval 0 / q.eval 0).im ≤ 0 := by
  classical
  rw [(IsAlgClosed.splits q).eval_derivative_div_eval_of_ne_zero h0,
    Finset.sum_multiset_map_count, Complex.im_sum]
  refine Finset.sum_nonpos fun z hz => ?_
  have hz0 : z.im ≤ 0 :=
    le_of_not_gt fun h => hq z h (Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp hz))
  rw [Complex.im_nsmul, nsmul_eq_mul, one_div, Complex.inv_im, Complex.sub_im,
    Complex.zero_im, zero_sub, neg_neg]
  exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
    (div_nonpos_of_nonpos_of_nonneg hz0 (Complex.normSq_nonneg _))

private theorem deriv_re_nonpos {f : ℂ → ℂ} {d : ℂ} (hd : HasDerivAt f d 0)
    (h0 : (f 0).im = 0) (hf : ∀ᶠ z in 𝓝 (0:ℂ), 0 < z.im → (f z).im ≤ 0) :
    d.re ≤ 0 := by
  let u (t : ℝ) := (t : ℂ) * Complex.I
  have hu : Tendsto u (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hc : Continuous u := Complex.continuous_ofReal.mul continuous_const
    simpa only [u, Complex.ofReal_zero, zero_mul] using
      (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  have hu' : Tendsto u (𝓝[>] (0:ℝ)) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hu, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (show 0 < t from ht).ne') Complex.I_ne_zero
  refine le_of_tendsto ((Complex.continuous_re.tendsto d).comp
    (hd.tendsto_slope_zero.comp hu')) ?_
  filter_upwards [hu.eventually hf, self_mem_nhdsWithin] with t ht ht'
  have him : (u t).im = t := by simp only [u, Complex.mul_I_im, Complex.ofReal_re]
  have hre : (u t).re = 0 := by simp only [u, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
  change ((u t)⁻¹ • (f (0 + u t) - f 0)).re ≤ 0
  rw [zero_add, smul_eq_mul, mul_comm, ← div_eq_mul_inv, Complex.div_re, hre,
    mul_zero, zero_div, zero_add, Complex.sub_im, h0, sub_zero]
  have hp : 0 < (u t).im := him.symm ▸ (show 0 < t from ht')
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (ht hp) hp.le)
    (Complex.normSq_nonneg _)

theorem rayleigh (P : ℂ → Polynomial ℂ) {p a b c : ℝ}
    (stable : ∀ s t : ℂ, 0 < s.im → 0 < t.im → (P t).eval s ≠ 0)
    (hA : HasDerivAt (fun t => (P t).eval 0) (b : ℂ) 0)
    (hB : HasDerivAt (fun t => (P t).derivative.eval 0) (c : ℂ) 0)
    (h0 : (P 0).eval 0 = (p : ℂ)) (h1 : (P 0).derivative.eval 0 = (a : ℂ))
    (hp : p ≠ 0) : c * p ≤ a * b := by
  have hn : (P 0).eval 0 ≠ 0 := h0 ▸ Complex.ofReal_ne_zero.mpr hp
  have hd := hB.fun_div hA hn
  rw [h0, h1, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    ← Complex.ofReal_pow, ← Complex.ofReal_div] at hd
  have he := deriv_re_nonpos hd (by rw [h1, h0, ← Complex.ofReal_div, Complex.ofReal_im])
    (by
      filter_upwards [hA.continuousAt.eventually_ne hn] with t ht him
      exact logDeriv_im_nonpos (P t) (fun s hs => stable s t hs him) ht)
  rw [Complex.ofReal_re, div_le_iff₀ (sq_pos_of_ne_zero hp), zero_mul] at he
  exact sub_nonpos.mp he

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
end
