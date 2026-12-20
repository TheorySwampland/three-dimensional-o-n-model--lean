module

public import ONModel3D.StatisticalMechanics.Directional.Depth
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Error from a finite observation window and its logarithmic buffer.
See ising-ii/random.md, lines 32 and 110–114. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

open Filter
open scoped Topology

def error (C c : ℝ) (B S : Finset Site) :=
  C * ∑ i ∈ S, Real.exp (-c * (depth B i : ℝ))

theorem error_box (C : ℝ) {c : ℝ} (hc : 0 < c) (S : Finset Site) :
    Tendsto (fun L => error C c (box L) S) atTop (𝓝 0) := by
  have ht (i : Site) :
      Tendsto (fun L => Real.exp (-c * (depth (box L) i : ℝ))) atTop (𝓝 0) := by
    have h : Tendsto (fun L => (depth (box L) i : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (depth_box i)
    simpa only [Function.comp_def, neg_mul] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (h.const_mul_atTop hc)
  simpa only [error, Finset.sum_const_zero, mul_zero] using
    (tendsto_finsetSum S (fun i _ => ht i)).const_mul C

theorem error_le {C c : ℝ} (hC : 0 < C) (hc : 0 < c) {B S : Finset Site} {t : ℝ}
    (hd : ∀ i ∈ S, Real.log S.card / c + t ≤ (depth B i : ℝ)) :
    error C c B S ≤ C * Real.exp (-c * t) := by
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, Finset.sum_empty]
    exact (Real.exp_pos _).le
  have hs : 0 < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  calc
    _ ≤ ∑ _i ∈ S, Real.exp (-c * (Real.log S.card / c + t)) :=
      Finset.sum_le_sum fun i hi => Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left (hd i hi) (neg_nonpos.mpr hc.le))
    _ = Real.exp (-c * t) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_add, neg_mul c (_ / _),
        mul_div_cancel₀ _ hc.ne', Real.exp_add, Real.exp_neg, Real.exp_log hs,
        ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]

end QFTModel.ONModel3D.StatisticalMechanics.Directional
end
end
