module

public import ONModel3D.StatisticalMechanics.LeeYang.Line
public import ONModel3D.StatisticalMechanics.LeeYang.Trace

/-! Reversing the line restriction of a homogeneous polynomial and bounding
directional derivatives, continuity/cone-heat.md, lines 60–70. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open Polynomial
open MvPolynomial (affineLineRestriction)

variable {ι : Type*} {d : ℕ} {P : MvPolynomial ι ℝ} {e v : ι → ℝ}

private theorem reverse_product (s : Multiset ℝ) {t : ℝ} (ht : t ≠ 0) :
    (s.map (fun r => 1 - r*t)).prod = t^s.card * (s.map (t⁻¹ - ·)).prod := by
  have h (r : ℝ) : 1 - r*t = t*(t⁻¹ - r) := by rw [mul_sub, mul_inv_cancel₀ ht, mul_comm t r]
  simp only [h, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate]

theorem line_reciprocal (hP : P.IsHomogeneous d) (he : P.HyperbolicAt e) (v : ι → ℝ) :
    affineLineRestriction e v P = C (MvPolynomial.eval e P) *
      ((affineLineRestriction v e P).roots.map fun r => 1 - C r * X).prod := by
  let q := affineLineRestriction v e P
  have hs : q.Splits := he.2 v
  have hdeg : q.natDegree = d := hP.natDegree_affineLineRestriction_eq v e he.1
  have hcard : q.roots.card = d := hs.natDegree_eq_card_roots.symm.trans hdeg
  have hlead : q.leadingCoeff = MvPolynomial.eval e P := by
    rw [← coeff_natDegree, hdeg]
    exact hP.coeff_affineLineRestriction v e
  apply Polynomial.funext
  intro t
  rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]
  by_cases ht : t = 0
  · subst t
    simp
  have heval : (affineLineRestriction e v P).eval t = t^d * q.eval t⁻¹ := by
    unfold q
    rw [line_eval, line_eval, ← hP.eval_smul, smul_add, smul_smul, mul_inv_cancel₀ ht,
      one_smul, add_comm]
  rw [heval, hs.eval_eq_prod_roots, hlead, mul_left_comm]
  change _ = _ * (q.roots.map (fun r => eval t (1 - C r * X))).prod
  simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X, reverse_product _ ht, hcard]

theorem splits_reciprocal (hP : P.IsHomogeneous d) (he : P.HyperbolicAt e) (v : ι → ℝ) :
    (affineLineRestriction e v P).Splits := by
  rw [line_reciprocal hP he v]
  refine (Splits.C _).mul (Splits.multisetProd fun p hp => ?_)
  obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hp
  apply Splits.of_natDegree_le_one
  exact (natDegree_sub_le _ _).trans (max_le (by simp)
    ((natDegree_C_mul_le _ _).trans natDegree_X_le))

theorem dir_bounds [Fintype ι] (hd : 0 < d) (hP : P.IsHomogeneous d)
    (he : P.HyperbolicAt e) (hn : ∀ t ∈ Set.Icc (-1:ℝ) 1, MvPolynomial.eval (e+t • v) P ≠ 0) :
    |MvPolynomial.eval e (dir v P) / MvPolynomial.eval e P| ≤ (d:ℝ) ∧
      MvPolynomial.eval e (dir v (dir v P)) / MvPolynomial.eval e P ≤
        ((d:ℝ)-1)/d * (MvPolynomial.eval e (dir v P) / MvPolynomial.eval e P)^2 := by
  let q := C ((MvPolynomial.eval e P)⁻¹) * affineLineRestriction e v P
  have hs : q.Splits := (splits_reciprocal hP he v).C_mul _
  have hdeg : q.natDegree ≤ d :=
    (natDegree_C_mul_le _ _).trans (hP.natDegree_affineLineRestriction_le e v)
  have h0 : q.eval 0 = 1 := by
    unfold q
    rw [eval_mul, eval_C, line_zero, inv_mul_cancel₀ he.1]
  have hne (t : ℝ) (ht : t ∈ Set.Icc (-1:ℝ) 1) : q.eval t ≠ 0 := by
    unfold q
    rw [eval_mul, eval_C, line_eval]
    exact mul_ne_zero (inv_ne_zero he.1) (hn t ht)
  have h := derivative_bounds hd hs hdeg h0 hne
  simp only [q, derivative_C_mul, eval_mul, eval_C, derivative_line, line_zero,
    ← div_eq_inv_mul] at h
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
end
