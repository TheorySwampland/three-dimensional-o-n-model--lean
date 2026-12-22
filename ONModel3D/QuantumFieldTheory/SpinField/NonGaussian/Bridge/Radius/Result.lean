module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Radius.Law

/-! Restore all residual edge factors and the external legs in the
vacuum loop decomposition. The product formula works for every residual
list, including repeated edges and coincident labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Radius

open MeasureTheory Loop

variable {I : Type} [Fintype I] [DecidableEq I]

private theorem single_prod (p : I → ℝ) (x : I) :
    (∏ v, p v ^ (if x = v then 1 else 0 : ℕ)) = p x := by
  rw [Finset.prod_eq_single_of_mem x (Finset.mem_univ _)]
  · simp
  · intro v _ hv
    simp [Ne.symm hv]

theorem end_prod (p : I → ℝ) (ends : List I) :
    (ends.map p).prod = ∏ v, p v ^ (ends.count v) := by
  induction ends with
  | nil => simp
  | cons x ends ih =>
    simp only [List.map_cons, List.prod_cons, List.count_cons, beq_iff_eq, ih,
      pow_add, Finset.prod_mul_distrib, single_prod]
    rw [mul_comm]

theorem edge_prod (p : I → ℝ) (r : List (I × I)) :
    (r.map (fun e => p e.1 * p e.2)).prod = ∏ v, p v ^ degreeNat v r := by
  induction r with
  | nil => simp [degreeNat]
  | cons e r ih =>
    rcases e with ⟨x,z⟩
    simp only [List.map_cons, List.prod_cons, degreeNat, ih,
      pow_add, Finset.prod_mul_distrib, single_prod]
    ac_rfl

/-- The moment formula for the normalized independent radii. Residual
incidence at the deleted vertex is forbidden by the support of its law. -/
theorem moment (y : I) (d r : List (I × I)) (ends : List I) :
    (∫ p, (ends.map p).prod * (r.map (fun e => p e.1 * p e.2)).prod ∂law y d) =
      Loop.factor y d r ends := by
  have he (p : I → ℝ) : (ends.map p).prod * (r.map (fun e => p e.1 * p e.2)).prod =
      ∏ v, p v ^ (degreeNat v r + ends.count v) := by
    rw [end_prod p ends, edge_prod p r]
    simp only [pow_add, Finset.prod_mul_distrib]
    rw [mul_comm]
  simp only [he]
  rw [law, integral_fintype_prod_eq_prod (fun v (p : ℝ) => p ^ (degreeNat v r + ends.count v)),
    Loop.factor]
  split
  · rename_i h
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [← degreeNat_cast, ← Nat.cast_add, ← radial_moment]
    by_cases hv : v = y
    · subst v
      rw [h.1, List.count_eq_zero_of_not_mem h.2]
      simp
    · rw [marginal, ite_eq_right hv]
  · rename_i h
    have hn : degreeNat y r + ends.count y ≠ 0 := by
      simpa only [ne_eq, Nat.add_eq_zero_iff, List.count_eq_zero] using h
    refine Finset.prod_eq_zero (Finset.mem_univ y) ?_
    rw [marginal, ite_eq_left rfl, integral_dirac, zero_pow hn]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Radius
end
