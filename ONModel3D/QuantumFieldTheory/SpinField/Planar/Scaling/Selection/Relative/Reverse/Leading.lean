module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Posterior.Build

/-! A formal change of coordinates tangent to the identity preserves
the first surviving homogeneous part. The proof works coefficient by
coefficient, without a radius of convergence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Reverse

open MvPowerSeries Finsupp
open scoped Classical

variable {ι : Type} {F : ι → MvPowerSeries ι ℝ}

private def term (a : ι → MvPowerSeries ι ℝ) (u : ι →₀ ℕ) :=
  u.prod fun i k => a i ^ k

private theorem next (a : ι → MvPowerSeries ι ℝ) (u : ι →₀ ℕ) (i : ι) :
    term a (single i 1 + u) = a i * term a u := by
  rw [term,Finsupp.prod_add_index' (fun _ => pow_zero _)
    (fun _ _ _ => pow_add _ _ _)]
  simp [term]

private theorem identity (u : ι →₀ ℕ) : term X u = monomial u 1 := by
  rw [monomial_eq',map_one,one_mul]
  rfl

private theorem linear (hz : ∀ i, constantCoeff (F i) = 0)
    (hd : ∀ i j, constantCoeff (pderiv j (F i)) = 0) (i : ι)
    (d : ι →₀ ℕ) (h : d.degree ≤ 1) :
    coeff d (step F i) = coeff d (X i) := by
  rw [step,map_add,add_eq_left]
  rcases h.eq_or_lt with e|e
  · have hm : d ∈ Set.range (fun j : ι => single j 1) := by
      rw [Finsupp.range_single_one]
      exact e
    obtain ⟨j,rfl⟩ := hm
    exact (first_read _ j).trans (hd i j)
  rw [(Finsupp.degree_eq_zero_iff _).mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ e)),
    coeff_zero_eq_constantCoeff_apply,hz]

private theorem initial (hz : ∀ i, constantCoeff (F i) = 0)
    (hd : ∀ i j, constantCoeff (pderiv j (F i)) = 0)
    (u d : ι →₀ ℕ) (h : d.degree ≤ u.degree) :
    coeff d (term (step F) u) = coeff d (term X u) := by
  by_cases hu : u = 0
  · simp only [hu,term,Finsupp.prod_zero_index]
  obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr hu
  have hm : single i 1 ≤ u :=
    single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
  obtain ⟨v,rfl⟩ := le_iff_exists_add.mp hm
  rw [map_add,degree_single] at h
  rw [next,next,coeff_mul,coeff_mul]
  refine Finset.sum_congr rfl fun a ha => ?_
  have he := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp ha)
  rw [map_add] at he
  by_cases he₀ : a.1.degree = 0
  · rw [(Finsupp.degree_eq_zero_iff _).mp he₀,coeff_zero_eq_constantCoeff_apply,
      coeff_zero_eq_constantCoeff_apply,step_zero hz,constantCoeff_X,zero_mul,zero_mul]
  rw [initial hz hd v a.2 (by omega)]
  rcases le_or_gt a.1.degree 1 with ht|ht
  · rw [linear hz hd i a.1 ht]
  have hm : a.2 ≠ v := fun e => by rw [e] at he; omega
  rw [identity,coeff_monomial_ne hm,mul_zero,mul_zero]
termination_by u.degree
decreasing_by subst_vars; rw [map_add,degree_single]; omega

theorem leading [Fintype ι] (hz : ∀ i, constantCoeff (F i) = 0)
    (hd : ∀ i j, constantCoeff (pderiv j (F i)) = 0)
    (p : MvPowerSeries ι ℝ) (d : ι →₀ ℕ) (h : ∀ e : ι →₀ ℕ, e.degree < d.degree → coeff e p = 0) :
    coeff d (subst (step F) p) = coeff d p := by
  calc
    _ = coeff d (subst X p) := by
      rw [coeff_subst (hasSubst_of_constantCoeff_zero (step_zero hz)),coeff_subst HasSubst.X]
      apply finsum_congr
      intro u
      rcases lt_or_ge u.degree d.degree with he|he
      · rw [h u he,zero_smul,zero_smul]
      exact congrArg (fun z : ℝ => coeff u p • z) (initial hz hd u d he)
    _ = _ := by rw [subst_self]; rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Reverse
end
