module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Substitution

/-! The neutral modes and a right inverse on the complementary
space. Only linear maps on the common core are needed to obtain the
exact formal center equation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Center

open Reference.Action Reference.Action.Series MvPowerSeries
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] {E : Type*} [AddCommGroup E] [Module ℝ E]
    {P G : Module.End ℝ E} {U : ι → E} {J : ι → E →ₗ[ℝ] ℝ}
    {r s : Series ι E} {n : ℕ}

structure Splits (P : Module.End ℝ E) (U : ι → E) (J : ι → E →ₗ[ℝ] ℝ)
    (G : Module.End ℝ E) : Prop where
  fixed : ∀ i, P (U i) = U i
  pin : ∀ i j, J i (U j) = if i = j then 1 else 0
  complement : ∀ i v, J i (G v) = 0
  inverse : ∀ v, G v - P (G v) = v - ∑ i, J i v • U i

def modes (U : ι → E) (F : ι → MvPowerSeries ι ℝ) : Series ι E :=
  ∑ i, F i • embed (U i)

def response (J : ι → E →ₗ[ℝ] ℝ) (r : Series ι E) (i : ι) : MvPowerSeries ι ℝ :=
  evaluate (J i) r

theorem term_modes (U : ι → E) (F : ι → MvPowerSeries ι ℝ) (d : ι →₀ ℕ) :
    term d (modes U F) = ∑ i, coeff d (F i) • U i := by
  rw [← sub_eq_zero,← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro L
  rw [map_sub,← evaluate_coeff,modes]
  simp only [map_sum,evaluate_smul,evaluate_embed,coeff_mul_C,map_smul,smul_eq_mul,sub_self]

theorem modes_zero (U : ι → E) : term 0 (modes U X) = 0 := by
  rw [term_modes]
  simp only [coeff_zero_eq_constantCoeff_apply,constantCoeff_X,zero_smul,Finset.sum_const_zero]

theorem modes_first (U : ι → E) (j : ι) : term (Finsupp.single j 1) (modes U X) = U j := by
  rw [term_modes]
  simp [coeff_index_single_X,ite_smul]

theorem Splits.normal (h : Splits P U J G) (r : Series ι E) (i : ι) :
    evaluate (J i) (modes U X + linear G r) = X i := by
  have hz : evaluate (J i) (linear G r) = 0 := by
    ext d
    rw [evaluate_coeff,term_linear,h.complement,map_zero]
  rw [map_add,hz,add_zero,modes,map_sum]
  simp [evaluate_smul,evaluate_embed,h.pin]

theorem Splits.linear_modes (h : Splits P U J G) : linear P (modes U X) = modes U X := by
  simp only [modes,map_sum,map_smul,linear_embed,h.fixed]

theorem Splits.solve (h : Splits P U J G) (r : Series ι E) :
    linear G r - linear P (linear G r) = r - modes U (response J r) := by
  apply Series.ext
  intro d
  simp only [map_sub,term_linear,h.inverse,term_modes,response,evaluate_coeff]

omit [Fintype ι] [DecidableEq ι] in
theorem response_zero (J : ι → E →ₗ[ℝ] ℝ) (hr : Flat r) (i : ι) :
    constantCoeff (response J r i) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply,response,evaluate_coeff,flat_initial hr,map_zero]

omit [Fintype ι] [DecidableEq ι] in
theorem response_deriv (J : ι → E →ₗ[ℝ] ℝ) (hr : Flat r) (i j : ι) :
    constantCoeff (pderiv j (response J r i)) = 0 := by
  rw [← first_read,response,evaluate_coeff,hr _ (by simp),map_zero,map_zero]

theorem change_modes (U : ι → E) {F : ι → MvPowerSeries ι ℝ}
    (hz : ∀ i, constantCoeff (F i) = 0) :
    change (step F) (modes U X) = modes U X + modes U F := by
  rw [modes,map_sum]
  simp only [change_smul (step_zero hz),subst_X (hasSubst_of_constantCoeff_zero (step_zero hz)),
    change_embed (step_zero hz),modes,step,add_smul,Finset.sum_add_distrib]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Center
end
