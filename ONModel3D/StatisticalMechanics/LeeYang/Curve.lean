module

public import ONModel3D.StatisticalMechanics.LeeYang.Collision
import Mathlib.Tactic.Linarith

/-! Fixed-degree monic curves and the sign of the first variation at
a multiple root, continuity/cone-heat.md, lines 91–124. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open Filter Polynomial
open scoped Topology

theorem monic_of_specialize {B : ℝ[X][X]} {d : ℕ}
    (hm : ∀ u : ℝ, (specialize B u).Monic)
    (hd : ∀ u : ℝ, (specialize B u).natDegree = d) : B.Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one d
  · refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => Polynomial.funext fun u => ?_
    rw [← coeff_specialize, eval_zero]
    exact coeff_eq_zero_of_natDegree_lt ((hd u).trans_lt hi)
  · apply Polynomial.funext
    intro u
    rw [← coeff_specialize, ← hd u, (hm u).coeff_natDegree, eval_one]

theorem eval_specialize_swap (B : ℝ[X][X]) (t u : ℝ) :
    (specialize B u).eval t = (specialize (Bivariate.swap B) t).eval u := by
  rw [specialize, specialize, map_evalRingHom_eval, map_evalRingHom_eval,
    ← coe_aevalAeval_eq_evalEval, ← coe_aevalAeval_eq_evalEval, Bivariate.aevalAeval_swap]

theorem hasDerivAt_variation (B : ℝ[X][X]) (t : ℝ) :
    HasDerivAt (fun u : ℝ => (specialize B u).eval t) ((variation B).eval t) 0 := by
  have he (p : ℝ[X]) : p.derivative.eval 0 = p.coeff 1 := by
    rw [← coeff_zero_eq_eval_zero, coeff_derivative]
    simp
  simp_rw [eval_specialize_swap B t]
  have h := (specialize (Bivariate.swap B) t).hasDerivAt 0
  rw [he, coeff_specialize] at h
  exact h

theorem collision_sign {B : ℝ[X][X]} {n : ℕ} (hb : B.Monic)
    (h0 : X^(n+2) ∣ specialize B 0) (hd : X^n ∣ variation B)
    (hs : ∀ᶠ t in 𝓝[<] (0 : ℝ), (specialize B t).Splits) :
    0 ≤ (specialize B 0).coeff (n+2) * (variation B).coeff n := by
  obtain ⟨h, he⟩ := h0
  have hm : (specialize B 0).Monic := hb.map (evalRingHom 0)
  rw [he] at hm
  have hh := (monic_X_pow (n+2)).of_mul_monic_left hm
  have hn := no_collision hh hb (n := n) he hd hs
  have hc : (specialize B 0).coeff (n+2) = h.eval 0 := by
    rw [he]
    simpa only [zero_add, coeff_zero_eq_eval_zero] using coeff_X_pow_mul h (n+2) 0
  rw [hc]
  linarith only [hn]

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
